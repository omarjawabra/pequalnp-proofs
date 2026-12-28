import RowActivation

/-! In a formula with one NOT, the inputs under that NOT have the opposite
polarity. Once the inverted signal has fallen, it cannot cause another
fall if the inputs under it only increase. -/
namespace NotCut
open TightExpressions LinkedExpressions ColumnPolarity

def pos : Expression → Multiset Nat
  | .input q => {q}
  | .binary _ l r => pos l + pos r
  | .inverse _ => 0

def neg : Expression → Multiset Nat
  | .input _ => 0
  | .binary _ l r => neg l + neg r
  | .inverse e => occurrences e

theorem parts (e : Expression) : pos e + neg e = occurrences e := by
  induction e with
  | input q => simp [pos,neg,occurrences]
  | inverse e _ => simp [pos,neg,occurrences]
  | binary op a b ha hb =>
    rw [pos,neg,occurrences,←ha,←hb]
    ac_rfl

def inc (S : Multiset Nat) (x y : Env) := ∀ q ∈ S, x q ≤ y q

theorem order (e : Expression) (cap : e.negations ≤ 1) (x y : Env)
    (hp : inc (pos e) x y) (hn : inc (neg e) y x) : e.eval x ≤ e.eval y := by
  induction e with
  | input q => exact hp q (by simp [pos])
  | inverse e _ =>
    rw [Expression.negations] at cap
    exact (show ∀ a b : Bool, b ≤ a → (!a) ≤ (!b) by decide) _ _ (mono e (by omega) hn)
  | binary op a b ha hb =>
    rw [Expression.negations] at cap
    exact gateMono op _ _ _ _
      (ha (by omega) (fun q h => hp q (Multiset.mem_add.mpr (Or.inl h)))
        (fun q h => hn q (Multiset.mem_add.mpr (Or.inl h))))
      (hb (by omega) (fun q h => hp q (Multiset.mem_add.mpr (Or.inr h)))
        (fun q h => hn q (Multiset.mem_add.mpr (Or.inr h))))

theorem unsigned (e : Expression) (h : e.negations = 0) : pos e = occurrences e := by
  induction e with
  | input _ => rfl
  | inverse _ _ => simp [Expression.negations] at h
  | binary op l r hl hr =>
    simp only [Expression.negations,Nat.add_eq_zero_iff] at h
    rw [pos,occurrences,hl h.1,hr h.2]

theorem oneFall (e : Expression) (cap : e.negations ≤ 1) (x y z w : Env)
    (xy : inc (pos e) x y) (yz : inc (neg e) y z) (zw : inc (pos e) z w) :
    e.eval x ≤ e.eval y ∨ e.eval z ≤ e.eval w := by
  induction e with
  | input q => exact Or.inl (xy q (by simp [pos]))
  | inverse e _ =>
    rw [Expression.negations] at cap
    have h := mono e (by omega) (x := y) (y := z) yz
    exact (show ∀ a b c d : Bool, b ≤ c → (!a) ≤ (!b) ∨ (!c) ≤ (!d) by decide) _ _ _ _ h
  | binary op a b ha hb =>
    rw [Expression.negations] at cap
    have ax : inc (pos a) x y := fun q h => xy q (Multiset.mem_add.mpr (Or.inl h))
    have bx : inc (pos b) x y := fun q h => xy q (Multiset.mem_add.mpr (Or.inr h))
    have az : inc (pos a) z w := fun q h => zw q (Multiset.mem_add.mpr (Or.inl h))
    have bz : inc (pos b) z w := fun q h => zw q (Multiset.mem_add.mpr (Or.inr h))
    by_cases s : a.negations = 0
    · have u := mono a s (x := x) (y := y) (unsigned a s ▸ ax)
      have v := mono a s (x := z) (y := w) (unsigned a s ▸ az)
      exact (hb (by omega) bx (fun q h => yz q (Multiset.mem_add.mpr (Or.inr h))) bz).imp
        (fun l => gateMono op _ _ _ _ u l) (fun l => gateMono op _ _ _ _ v l)
    · have t : b.negations = 0 := by omega
      have u := mono b t (x := x) (y := y) (unsigned b t ▸ bx)
      have v := mono b t (x := z) (y := w) (unsigned b t ▸ bz)
      exact (ha (by omega) ax (fun q h => yz q (Multiset.mem_add.mpr (Or.inl h))) az).imp
        (fun l => gateMono op _ _ _ _ l u) (fun l => gateMono op _ _ _ _ l v)

theorem absentOpposite {E : Expression} {p : Nat} (n : (occurrences E).count p ≤ 1)
    (h : p ∈ pos E) : p ∉ neg E := by
  rw [←parts,Multiset.count_add] at n
  have := Multiset.count_pos.mpr h
  exact Multiset.count_eq_zero.mp (by omega)

theorem forcedNeg {E : Expression} (cap : E.negations ≤ 1) {x y : Env}
    (h : ¬ E.eval x ≤ E.eval y) (xy : inc (occurrences E) x y) :
    ∃ q ∈ neg E, ¬ y q ≤ x q := by
  by_contra no
  apply h
  apply order E cap
  · intro q hq
    apply xy
    rw [←parts]
    exact Multiset.mem_add.mpr (Or.inl hq)
  · intro q hq
    by_contra fail
    exact no ⟨q,hq,fail⟩

#print axioms oneFall
end NotCut
