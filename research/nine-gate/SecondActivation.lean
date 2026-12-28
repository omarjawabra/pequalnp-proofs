import SecondBinding

namespace ColumnPolarity

open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables

structure Context (u v : Nat) (F G E : Expression) (label : Nat → Fin 7) : Prop where
  ok : ready (two u v F G E) label
  live : (two u v F G E).realBindings
  budget : (two u v F G E).sharing ≤ 2
  rawBound : ∀ p ∈ (two u v F G E).free, p < 10
  tagU : 10 ≤ u

variable {u v : Nat} {F G E : Expression} {label : Nat → Fin 7}
variable {p : Nat} {j : Fin 4}

structure Later (u v : Nat) (F G E : Expression) (label : Nat → Fin 7) (j : Fin 4) (p : Nat)
    extends Context u v F G E label where
  hp : p ∈ (two u v F G E).free
  outside : p ∉ occurrences F
  move : changes (two u v F G E).free p (input label 3) (input label j)
  bad : ¬ chain (programTable (two u v F G E) label) j

namespace Later

theorem once (d : Later u v F G E label j p) : (tail v G E).free.count p = 1 :=
  tailSingle d.ok.1 d.hp d.outside

theorem vary (d : Later u v F G E label j p) :
    changes (tail v G E).free p (state u F label 3) (state u F label j) :=
  tailChanges d.outside d.move

theorem part (d : Later u v F G E label j p) : p ∈ occurrences G :=
  lastUnate d.once d.vary d.bad

theorem signs (d : Later u v F G E label j p) :
    F.negations = 0 ∧ G.negations = 0 ∧ E.negations = 1 := by
  have cap := d.ok.2.1
  simp only [Program.negations] at cap
  have h := restSign d.once d.part d.vary d.bad (by omega)
  exact ⟨by omega,h⟩

theorem sameFirst (d : Later u v F G E label j p) (i : Fin 5) :
    F.eval (input label j i) = F.eval (input label 3 i) := by
  apply agrees
  intro q h
  exact ((d.move i q (Multiset.mem_add.mpr (Or.inl h))).2
    (by rintro rfl; exact d.outside h)).symm

theorem rowHigh {i : Fin 5} {r : Nat} (hr : input label 3 i r = true) :
    (label r).val = i.val := by
  simp only [input,bits,decide_eq_true_eq] at hr
  split at hr <;> omega

theorem lowAtEmpty (label : Nat → Fin 7) (q : Nat) : input label 3 4 q = false := by
  simp only [input,bits,decide_eq_false_iff_not]
  split <;> omega

/-- If the second component changes while the chosen column is inactive at
the implicit row, its row signal comes from the first or second component. -/
theorem hit (d : Later u v F G E label j p) (i : Fin 5)
    (off : G.eval (state u F label j 4) = false)
    (diff : programTable (two u v F G E) label i 3 ≠ programTable (two u v F G E) label i j) :
    ∃ r, (r ∈ occurrences F ∨ (r ∈ occurrences G ∧ r ≠ u)) ∧ input label 3 i r = true := by
  by_contra none
  have first : F.eval (input label 3 i) = F.eval (input label 3 4) := by
    apply agrees
    intro r h
    rw [lowAtEmpty]
    exact Bool.eq_false_iff.mpr (fun a => none ⟨r,Or.inl h,a⟩)
  have shift : G.eval (state u F label j i) = G.eval (state u F label j 4) := by
    apply agrees
    intro r h
    by_cases eq : r = u
    · subst r
      simp only [state,Function.update_self,d.sameFirst,first]
    · have low := Bool.eq_false_iff.mpr (fun a => none ⟨r,Or.inr ⟨h,eq⟩,a⟩)
      simp only [state,Function.update_of_ne eq]
      rw [rowOrColumn label j i r,low,Bool.false_or]
  apply diff
  apply restOnly d.once d.part (x := state u F label 3 i) (y := state u F label j i)
    (fun q h => (d.vary i q h).2)
  apply Bool.le_antisymm (mono G d.signs.2.1
    (fun q h => (d.vary i q (Multiset.mem_add.mpr (Or.inl h))).1))
  rw [shift,off]
  exact Bool.false_le _

theorem hidden (d : Later u v F G E label j p) (i : Fin 5)
    (hit : ∃ r, (r ∈ occurrences F ∨ (r ∈ occurrences G ∧ r ≠ u)) ∧ input label 3 i r = true)
    (q : Nat) (hq : q ∈ occurrences E) (qu : q ≠ u) (qv : q ≠ v) : input label 3 i q = false := by
  obtain ⟨r,hr,high⟩ := hit
  have qm : q ∈ (occurrences E).filter (· ≠ v) := Multiset.mem_filter.mpr ⟨hq,qv⟩
  have m : q ∈ (tail v G E).free.filter (· ≠ u) :=
    Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inr qm),qu⟩
  have free : q ∈ (two u v F G E).free := Multiset.mem_add.mpr (Or.inr m)
  have rf : r ∈ (two u v F G E).free := by
    rcases hr with h | ⟨h,e⟩
    · exact Multiset.mem_add.mpr (Or.inl h)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inl h),e⟩))
  apply Bool.eq_false_iff.mpr
  intro h
  have same := d.ok.2.2.1 (Multiset.mem_toFinset.mpr rf) (Multiset.mem_toFinset.mpr free)
    (Fin.ext ((rowHigh high).trans (rowHigh h).symm))
  subst r
  have nd := Multiset.nodup_add.mp d.ok.1
  have out : q ∉ occurrences F := fun h => Multiset.disjoint_left.mp nd.2.2 h m
  have single := tailSingle d.ok.1 free out
  have g := Multiset.count_pos.mpr ((hr.resolve_left out).1)
  have e := Multiset.count_pos.mpr qm
  simp only [Program.free,Multiset.count_add] at single
  omega

end Later
end ColumnPolarity
