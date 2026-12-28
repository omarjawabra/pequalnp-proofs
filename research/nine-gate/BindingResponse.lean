import SecondActivation

namespace ColumnPolarity
open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables
namespace Later

variable {u v : Nat} {F G E : Expression} {label : Nat → Fin 7} {p : Nat} {j : Fin 4}

theorem zero (F : Expression) (sign : F.negations = 0) (label : Nat → Fin 7) :
    F.eval (input label 3 4) = false := by
  induction F with
  | input q => exact lowAtEmpty label q
  | inverse e _ => simp [Expression.negations] at sign
  | binary op l r hl hr =>
    simp only [Expression.negations,Nat.add_eq_zero_iff] at sign
    simp [Expression.eval,hl sign.1,hr sign.2]

theorem forced (d : Later u v F G E label j p) (i : Fin 5)
    (off : G.eval (state u F label j 4) = false)
    (diff : programTable (two u v F G E) label i 3 ≠ programTable (two u v F G E) label i j) :
    let a := F.eval (input label 3 i)
    programTable (two u v F G E) label i 3 = response u v E a false ∧
    programTable (two u v F G E) label i j = response u v E a true ∧
    (a = false ∨ u ∈ occurrences G) := by
  have hit := d.hit i off diff
  have evaluation (b : Bool) :
      E.eval (Function.update (state u F label 3 i) v b) =
      response u v E (F.eval (input label 3 i)) b := by
    apply agrees
    intro q hq
    by_cases qv : q = v
    · subst q; simp
    · by_cases qu : q = u
      · subst q; simp [state,qv]
      · simp only [state,Function.update_of_ne qv,Function.update_of_ne qu]
        exact d.hidden i hit q hq qu qv
  have left : programTable (two u v F G E) label i 3 =
      response u v E (F.eval (input label 3 i)) (G.eval (state u F label 3 i)) :=
    evaluation _
  have right : programTable (two u v F G E) label i j =
      response u v E (F.eval (input label 3 i)) (G.eval (state u F label j i)) := by
    refine Eq.trans ?_ (evaluation _)
    exact (restOnly d.once d.part (x := state u F label 3 i) (y := state u F label j i)
      (fun q h => (d.vary i q h).2) (rfl : G.eval (state u F label j i) = _)).symm
  have ne : G.eval (state u F label 3 i) ≠ G.eval (state u F label j i) := by
    intro eq
    exact diff (left.trans (by rw [eq,←right]))
  have le := mono G d.signs.2.1 (x := state u F label 3 i) (y := state u F label j i)
    (fun q h => (d.vary i q (Multiset.mem_add.mpr (Or.inl h))).1)
  have strict : G.eval (state u F label 3 i) = false ∧ G.eval (state u F label j i) = true := by
    revert ne le
    generalize G.eval (state u F label 3 i) = x
    generalize G.eval (state u F label j i) = y
    cases x <;> cases y <;> decide
  rw [strict.1] at left
  rw [strict.2] at right
  refine ⟨left,right,?_⟩
  by_cases h : u ∈ occurrences G
  · exact Or.inr h
  left
  rw [←zero F d.signs.1 label]
  apply agrees
  intro q hq
  rw [lowAtEmpty]
  apply Bool.eq_false_iff.mpr
  intro hi
  have same : G.eval (state u F label j i) = G.eval (state u F label j 4) := by
    apply agrees
    intro r hr
    have ru : r ≠ u := by rintro rfl; contradiction
    simp only [state,Function.update_of_ne ru]
    have low : input label 3 i r = false := by
      apply Bool.eq_false_iff.mpr
      intro high
      have mem : r ∈ (tail v G E).free.filter (· ≠ u) :=
        Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inl hr),ru⟩
      have a : q ∈ (two u v F G E).free := Multiset.mem_add.mpr (Or.inl hq)
      have b : r ∈ (two u v F G E).free := Multiset.mem_add.mpr (Or.inr mem)
      have eq := d.ok.2.2.1 (Multiset.mem_toFinset.mpr a) (Multiset.mem_toFinset.mpr b)
        (Fin.ext ((rowHigh hi).trans (rowHigh high).symm))
      subst r
      exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp d.ok.1).2.2 hq mem
    rw [rowOrColumn label j i r, low,Bool.false_or]
  exact Bool.noConfusion (strict.2.symm.trans (same.trans off))

theorem active (d : Later u v F G E label j p) (i : Fin 5) :
    G.eval (state u F label j i) = true := by
  have base : G.eval (state u F label j 4) = true := by
    by_contra h
    have off := Bool.eq_false_iff.mpr h
    have bad := d.bad
    unfold chain Ordered at bad
    rw [not_or] at bad
    replace bad := And.intro (not_forall.mp bad.1) (not_forall.mp bad.2)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := bad
    have neA : programTable (two u v F G E) label a 3 ≠ programTable (two u v F G E) label a j :=
      fun e => ha (le_of_eq e)
    have neB : programTable (two u v F G E) label b 3 ≠ programTable (two u v F G E) label b j :=
      fun e => hb (le_of_eq e.symm)
    obtain ⟨al,ar,ax⟩ := d.forced a off neA
    obtain ⟨bl,br,bx⟩ := d.forced b off neB
    have rel : F.eval (input label 3 b) = F.eval (input label 3 a) ∨
        Ordered (response u v E false) (response u v E true) := by
      by_cases used : u ∈ occurrences G
      · exact Or.inr (responseOrder d.live d.budget used)
      · exact Or.inl ((bx.resolve_right used).trans (ax.resolve_right used).symm)
    apply noReversal _ _ _ rel
    rw [←bl,←br,←al,←ar]
    have pair : ∀ a b : Bool, ¬ a ≤ b → a = true ∧ b = false := by decide
    exact ⟨(pair _ _ hb).2,(pair _ _ hb).1,pair _ _ ha⟩
  apply Bool.le_antisymm (Bool.le_true _)
  rw [←base]
  apply mono G d.signs.2.1
  intro q _
  by_cases same : q = u
  · subst q
    simp only [state,Function.update_self,d.sameFirst,zero F d.signs.1,Bool.false_le]
  · simp only [state,Function.update_of_ne same]
    rw [rowOrColumn label j i q]
    exact Bool.le_iff_imp.mpr (by intro h; simp [h])

#print axioms active
end Later
end ColumnPolarity
