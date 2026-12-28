import ColumnBound

/-! A pin read at most once has a fixed direction of influence.
A monotone first binding can carry at most one incomparable column. -/
namespace ColumnPolarity

open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables
abbrev Env := Nat → Bool

def Ordered {ι : Type} (a b : ι → Bool) : Prop :=
  (∀ i, a i ≤ b i) ∨ (∀ i, b i ≤ a i)

def changes {ι : Type} (S : Multiset Nat) (p : Nat) (x y : ι → Env) : Prop :=
  ∀ i, ∀ q ∈ S, x i q ≤ y i q ∧ (q ≠ p → x i q = y i q)

theorem agrees (E : Expression) {x y : Env} (agree : ∀ q ∈ occurrences E, x q = y q) :
    E.eval x = E.eval y := by
  induction E with
  | input q => exact agree q (by simp [occurrences])
  | binary op l r hl hr =>
    have a := hl (fun q h => agree q (Multiset.mem_add.mpr (Or.inl h)))
    have b := hr (fun q h => agree q (Multiset.mem_add.mpr (Or.inr h)))
    simp only [Expression.eval,a,b]
  | inverse e h => simp only [Expression.eval,h agree]

theorem progAgrees (P : Program) {x y : Env} (agree : ∀ q ∈ P.free, x q = y q) :
    P.eval x = P.eval y := by
  induction P generalizing x y with
  | output e => exact agrees e agree
  | bind w e body ih =>
    have ex := agrees e (x := x) (y := y) (fun q h => agree q (Multiset.mem_add.mpr (Or.inl h)))
    apply ih
    intro q h
    by_cases same : q = w
    · subst q
      simp [ex]
    · simpa only [Function.update_of_ne same] using
        agree q (Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨h,same⟩)))

def gate (op x y : Bool) := if op then x || y else x && y

theorem gateMono : ∀ op a b c d, a ≤ c → b ≤ d → gate op a b ≤ gate op c d := by decide

theorem mono (E : Expression) (sign : E.negations = 0) {x y : Env}
    (inc : ∀ q ∈ occurrences E, x q ≤ y q) : E.eval x ≤ E.eval y := by
  induction E with
  | input q => exact inc q (by simp [occurrences])
  | binary op l r hl hr =>
    simp only [Expression.negations,Nat.add_eq_zero_iff] at sign
    exact gateMono op _ _ _ _
      (hl sign.1 (fun q h => inc q (Multiset.mem_add.mpr (Or.inl h))))
      (hr sign.2 (fun q h => inc q (Multiset.mem_add.mpr (Or.inr h))))
  | inverse e _ => simp [Expression.negations] at sign

theorem unate {ι : Type} (E : Expression) (p : Nat) {x y : ι → Env}
    (single : (occurrences E).count p ≤ 1) (vary : changes (occurrences E) p x y) :
    Ordered (fun i => E.eval (x i)) (fun i => E.eval (y i)) := by
  induction E with
  | input q => exact Or.inl fun i => (vary i q (by simp [occurrences])).1
  | inverse e ih =>
    have flip : ∀ a b : Bool, a ≤ b → (!b) ≤ (!a) := by decide
    rcases ih single vary with le | ge
    · exact Or.inr fun i => flip _ _ (le i)
    · exact Or.inl fun i => flip _ _ (ge i)
  | binary op l r hl hr =>
    rw [occurrences,Multiset.count_add] at single
    have vl : changes (occurrences l) p x y :=
      fun i q h => vary i q (Multiset.mem_add.mpr (Or.inl h))
    have vr : changes (occurrences r) p x y :=
      fun i q h => vary i q (Multiset.mem_add.mpr (Or.inr h))
    by_cases pin : p ∈ occurrences l
    · have pos := Multiset.count_pos.mpr pin
      have absent : p ∉ occurrences r := Multiset.count_eq_zero.mp (by omega)
      have eq (i : ι) : r.eval (x i) = r.eval (y i) :=
        agrees r fun q h => (vr i q h).2 (by rintro rfl; contradiction)
      rcases hl (by omega) vl with le | ge
      · exact Or.inl fun i => gateMono op _ _ _ _ (le i) (eq i).le
      · exact Or.inr fun i => gateMono op _ _ _ _ (ge i) (eq i).ge
    · have eq (i : ι) : l.eval (x i) = l.eval (y i) :=
        agrees l fun q h => (vl i q h).2 (by rintro rfl; contradiction)
      rcases hr (by omega) vr with le | ge
      · exact Or.inl fun i => gateMono op _ _ _ _ (eq i).le (le i)
      · exact Or.inr fun i => gateMono op _ _ _ _ (eq i).ge (ge i)

def chain (A : Grid) (j : Fin 4) : Prop := Ordered (fun i => A i 3) (fun i => A i j)

theorem comparableOfChain (A : Grid) (j : Fin 4) (hj : j ≠ 3) (h : chain A j) : comparable A := by
  rcases h with le | ge
  · exact ⟨3,j,Ne.symm hj,fun i => Bool.le_iff_imp.mp (le i)⟩
  · exact ⟨j,3,hj,fun i => Bool.le_iff_imp.mp (ge i)⟩

theorem exceptionSparse (A : Grid) (e : exceptional A) (a b : Fin 4)
    (a3 : a ≠ 3) (b3 : b ≠ 3) (ab : a ≠ b) (ha : chain A a) (hb : chain A b) : False := by
  obtain ⟨r,c,ontoR,ontoC,rfl⟩ := e
  let related (i j : Fin 4) :=
    (∀ k, table 898915 k i ≤ table 898915 k j) ∨ (∀ k, table 898915 k j ≤ table 898915 k i)
  have sparse : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → related i j → related i k → False := by
    unfold related
    decide +kernel
  have pull (j : Fin 4) (h : chain (fun i k => table 898915 (r i) (c k)) j) : related (c 3) (c j) := by
    rcases h with le | ge
    · left; intro i; obtain ⟨k,rfl⟩ := ontoR i; exact le k
    · right; intro i; obtain ⟨k,rfl⟩ := ontoR i; exact ge k
  have inj := ((Fintype.bijective_iff_surjective_and_card c).mpr ⟨ontoC,rfl⟩).1
  exact sparse _ _ _ (inj.ne (Ne.symm a3)) (inj.ne (Ne.symm b3)) (inj.ne ab) (pull a ha) (pull b hb)

#print axioms unate
#print axioms exceptionSparse

end ColumnPolarity
