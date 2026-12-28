import Orbit

namespace Ports
open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables ColumnPolarity

structure Net where
  u : Nat
  v : Nat
  f : Expression
  g : Expression
  e : Expression
  lab : Nat → Fin 7
  ctx : Context u v f g e lab

namespace Net
variable (N : Net)

abbrev P := two N.u N.v N.f N.g N.e
abbrev A := programTable N.P N.lab
abbrev x (i : Fin 5) (j : Fin 4) := input N.lab j i
abbrev first (i : Fin 5) (j : Fin 4) := N.f.eval (N.x i j)
abbrev mid (i : Fin 5) (j : Fin 4) (a : Bool) := N.g.eval (Function.update (N.x i j) N.u a)
abbrev second (i : Fin 5) (j : Fin 4) := N.mid i j (N.first i j)
abbrev wires (i : Fin 5) (j : Fin 4) (a b : Bool) :=
  Function.update (Function.update (N.x i j) N.u a) N.v b
abbrev last (i : Fin 5) (j : Fin 4) (a b : Bool) := N.e.eval (N.wires i j a b)
theorem eval (i j) : N.A i j = N.last i j (N.first i j) (N.second i j) := rfl

def viaF (i : Fin 5) (j : Fin 4) (k : Fin 5) (l : Fin 4) :=
  N.first i j = true ∧ N.mid i j = N.mid k l ∧ N.last i j = N.last k l
def viaG (i : Fin 5) (j : Fin 4) (k : Fin 5) (l : Fin 4) :=
  N.second i j = true ∧ N.first i j = N.first k l ∧ N.last i j = N.last k l

def FR (r : Fin 5) := ∀ j, N.viaF r j 4 j
def GR (r : Fin 5) := ∀ j, N.viaG r j 4 j
def FC (a : Fin 4) := ∀ i, N.viaF i a i 3
def GC (a : Fin 4) := ∀ i, N.viaG i a i 3

variable {N : Net}
theorem throughF {i j k l} (h : N.viaF i j k l) :
    N.A i j = N.last k l true (N.mid k l true) := by
  rw [N.eval,h.2.2]
  unfold second
  rw [h.1,h.2.1]

theorem throughG {i j k l} (h : N.viaG i j k l) :
    N.A i j = N.last k l (N.first k l) true := by
  rw [N.eval,h.2.2,h.1,h.2.1]

theorem liftF {i j k l p} (part : p ∈ occurrences N.f)
    (mv : ∀ q ∈ N.P.free, q ≠ p → N.x k l q = N.x i j q) (high : N.first i j = true) :
    N.viaF i j k l := by
  have un (q : Nat) (hq : q ∈ (tail N.v N.g N.e).free) (ne : q ≠ N.u) :
      N.x i j q = N.x k l q := by
    have m : q ∈ (tail N.v N.g N.e).free.filter (· ≠ N.u) := Multiset.mem_filter.mpr ⟨hq,ne⟩
    refine (mv q (Multiset.mem_add.mpr (Or.inr m)) ?_).symm
    rintro rfl
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp N.ctx.ok.1).2.2 part m
  refine ⟨high,?_,?_⟩
  · funext a
    apply agrees
    intro q h
    by_cases e : q = N.u
    · subst q; simp
    · simpa only [Function.update_of_ne e] using un q (Multiset.mem_add.mpr (Or.inl h)) e
  · funext a b
    apply agrees
    intro q h
    unfold wires
    by_cases e : q = N.v
    · subst q; simp
    · rw [Function.update_of_ne e,Function.update_of_ne e]
      by_cases z : q = N.u
      · subst q; simp
      · simpa only [Function.update_of_ne z] using
          un q (Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨h,e⟩))) z

theorem liftG {i j k l p} (part : p ∈ occurrences N.g)
    (count : (tail N.v N.g N.e).free.count p = 1)
    (mv : ∀ q ∈ N.P.free, q ≠ p → N.x k l q = N.x i j q)
    (high : N.second i j = true) (same : N.first i j = N.first k l) :
    N.viaG i j k l := by
  refine ⟨high,same,?_⟩
  funext a b
  symm
  apply restOnly count part (x := Function.update (N.x k l) N.u a)
    (y := Function.update (N.x i j) N.u a) _ (rfl : b = b)
  intro q h ne
  by_cases z : q = N.u
  · subst q; simp
  · simpa only [Function.update_of_ne z] using
      mv q (Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨h,z⟩))) ne

theorem classifiedCol (N : Net) (a : Fin 4) (bad : ¬Orbit.cc N.A 3 a) :
    N.FC a ∨ (N.GC a ∧ N.f.negations = 0 ∧ N.g.negations = 0 ∧ N.e.negations = 1) := by
  have ne : a ≠ 3 := by rintro rfl; exact bad (Or.inl fun _ => le_rfl)
  obtain ⟨p,hp,mv⟩ := columnMove N.ctx.ok.2.2.1 a ne N.ctx.ok.2.2.2.1
  by_cases part : p ∈ occurrences N.f
  · have active := activate N.ctx.ok.1 (firstSign N.ctx.ok part mv bad) N.ctx.ok.2.2.1 part mv bad
    exact Or.inl fun i => liftF part (fun q h => (mv i q h).2) (active i)
  · have d : Later N.u N.v N.f N.g N.e N.lab a p := ⟨N.ctx,hp,part,mv,bad⟩
    exact Or.inr ⟨fun i => liftG d.part d.once (fun q h => (mv i q h).2) (d.active i)
      (d.sameFirst i),d.signs⟩

theorem classifiedRow (N : Net) (r : Fin 5) (bad : ¬Orbit.rc N.A 4 r)
    (zero : N.f.negations = 0) : N.FR r ∨ N.GR r := by
  have ne : r ≠ 4 := by rintro rfl; exact bad (Or.inl fun _ => le_rfl)
  obtain ⟨p,hp,mv⟩ := RowPolarity.rowMove N.ctx.ok.2.2.1 r ne N.ctx.ok.2.2.2.1
  by_cases part : p ∈ occurrences N.f
  · have act := RowPolarity.activate N.ctx.ok.1 zero N.ctx.ok.2.2.1 part mv bad
    exact Or.inl fun j => liftF part (fun q h => (mv j q h).2) (act j)
  · have d : RowPolarity.Later N.u N.v N.f N.g N.e N.lab r p := ⟨N.ctx,hp,part,mv,bad⟩
    exact Or.inr fun j => liftG d.part d.once (fun q h => (mv j q h).2) (d.active j)
      (d.sameFirst j)

end Net
end Ports
