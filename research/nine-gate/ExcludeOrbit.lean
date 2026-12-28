import MixedCell

namespace Ports.Net
open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables ColumnPolarity
open NotCut

variable {N : Net} {r s : Fin 5} {a b : Fin 4}

theorem negativeBlocked (d : Cross N r s a b) (i : Fin 5) (j : Fin 4)
    (base : N.last 4 3 false false = false) (high : N.last 4 j false false = true) :
    inc (neg N.e) (N.wires i j false false) (N.wires i 3 false false) := by
  have ne : j ≠ 3 := by rintro rfl; simp [base] at high
  obtain ⟨p,_,mv⟩ := columnMove N.ctx.ok.2.2.1 j ne N.ctx.ok.2.2.2.1
  intro q hq
  by_contra h
  obtain ⟨u,v,diff⟩ := diffRaw (fun e => h (le_of_eq e))
  have mem : q ∈ occurrences N.e := by rw [←parts]; exact Multiset.mem_add.mpr (Or.inr hq)
  have same : q = p := by
    by_contra z
    exact diff ((mv i q (occursRaw mem u v)).2 z).symm
  subst p
  have dec : N.last 4 j false false ≤ N.last 4 3 false false := by
    apply order N.e d.e1.le
    · intro t ht
      by_cases tv : t = N.v
      · subst t; simp [wires]
      by_cases tu : t = N.u
      · subst t; simp [wires,tv]
      have mt : t ∈ occurrences N.e := by rw [←parts]; exact Multiset.mem_add.mpr (Or.inl ht)
      have tq : t ≠ q := by
        rintro rfl
        exact absentOpposite (exclusive mem u v).1 ht hq
      simpa only [wires,Function.update_of_ne tv,Function.update_of_ne tu] using
        ((mv 4 t (occursRaw mt tu tv)).2 tq).ge
    · intro t _
      exact up (up (N.risingRow 4 j) le_rfl) le_rfl t
  rw [base,high] at dec
  exact (by decide : ¬true ≤ false) dec

theorem positiveBlocked (d : Cross N r s a b) (i : Fin 5) (j : Fin 4)
    (high : N.last 4 j false false = true) (low : N.last i j false false = false)
    (bit : Bool) : inc (pos N.e) (N.wires i 3 true bit) (N.wires 4 3 true true) := by
  have ne : i ≠ 4 := by rintro rfl; simp [high] at low
  obtain ⟨p,_,mv⟩ := RowPolarity.rowMove N.ctx.ok.2.2.1 i ne N.ctx.ok.2.2.2.1
  have fail : ¬ N.last 4 j false false ≤ N.last i j false false := by rw [high,low]; decide
  obtain ⟨t,ht,htn⟩ := forcedNeg d.e1.le fail
    (fun q _ => up (up (N.risingCol i j) le_rfl) le_rfl q)
  obtain ⟨tu,tv,diff⟩ := diffRaw (fun e => htn (le_of_eq e))
  have mt : t ∈ occurrences N.e := by rw [←parts]; exact Multiset.mem_add.mpr (Or.inr ht)
  have same : t = p := by
    by_contra z
    exact diff ((mv j t (occursRaw mt tu tv)).2 z).symm
  subst p
  intro q hq
  by_cases v : q = N.v
  · subst q; simp [wires]
  by_cases u : q = N.u
  · subst q; simp [wires,v]
  have mem : q ∈ occurrences N.e := by rw [←parts]; exact Multiset.mem_add.mpr (Or.inl hq)
  have qt : q ≠ t := by
    rintro rfl
    exact absentOpposite (exclusive mt tu tv).1 hq ht
  simp only [wires,Function.update_of_ne v,Function.update_of_ne u]
  exact le_of_eq ((mv 3 q (occursRaw mem u v)).2 qt).symm

theorem impossible (d : Cross N r s a b) : False := by
  obtain ⟨_,_,w,i,j,x,y,off,ha,hb,cond⟩ := d.pattern
  have row := d.rowOff i off
  have col := d.colOff i j y ha hb
  have both := d.bothOff i j x col row cond
  rw [N.eval,col.1,col.2] at x
  rw [N.eval,both.1,both.2] at y
  rw [N.eval,(d.fc i).2.2,(d.fc i).1] at ha
  rw [N.eval,(d.gc r).2.2,(d.fr 3).2.2,(d.gc r).1,(d.gc r).2.1,(d.fr 3).1] at w
  have negOK : inc (neg N.e) (N.wires i j false false) (N.wires i 3 true (N.second i a)) := by
    have early : inc (neg N.e) (N.wires i j false false) (N.wires i 3 false false) := by
      rcases cond with h | h
      · subst j; exact fun _ _ => le_rfl
      · rw [N.eval,d.empty.1,d.empty.2] at h
        exact negativeBlocked d i j h x
    intro q h
    exact (early q h).trans (up (up (fun t => le_refl (N.x i 3 t)) (Bool.false_le true))
      (Bool.false_le _) q)
  have dichotomy := oneFall N.e d.e1.le (N.wires 4 j false false) (N.wires i j false false)
    (N.wires i 3 true (N.second i a)) (N.wires 4 3 true true)
    (fun q _ => up (up (N.risingCol i j) le_rfl) le_rfl q)
    negOK (positiveBlocked d i j x y _)
  change N.last 4 j false false ≤ N.last i j false false ∨
    N.last i 3 true (N.second i a) ≤ N.last 4 3 true true at dichotomy
  rw [x,y,ha,w] at dichotomy
  exact (by decide : ¬(true ≤ false ∨ true ≤ false)) dichotomy

theorem exclude (N : Net) : ¬exceptional N.A := by
  intro h
  obtain ⟨_,_,_,_,d⟩ := cross h
  exact impossible d

#print axioms exclude
end Ports.Net
