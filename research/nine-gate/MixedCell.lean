import SilentPins

namespace Ports.Net
open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables ColumnPolarity
variable {N : Net} {r s : Fin 5} {a b : Fin 4}

theorem exclusive {q : Nat} (hq : q ∈ occurrences N.e) (hu : q ≠ N.u) (hv : q ≠ N.v) :
    (occurrences N.e).count q ≤ 1 ∧ q ∉ occurrences N.f ∧ q ∉ occurrences N.g := by
  have mem : q ∈ (tail N.v N.g N.e).free.filter (· ≠ N.u) :=
    Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨hq,hv⟩)),hu⟩
  have raw : q ∈ N.P.free := Multiset.mem_add.mpr (Or.inr mem)
  have outside : q ∉ occurrences N.f :=
    fun h => Multiset.disjoint_left.mp (Multiset.nodup_add.mp N.ctx.ok.1).2.2 h mem
  have single := tailSingle N.ctx.ok.1 raw outside
  simp only [Program.free,Multiset.count_add,filterCountAway _ _ hv] at single
  have pos := Multiset.count_pos.mpr hq
  exact ⟨by omega,outside,Multiset.count_eq_zero.mp (by omega)⟩

theorem diffRaw {i j k l a b q} (h : N.wires i j a b q ≠ N.wires k l a b q) :
    q ≠ N.u ∧ q ≠ N.v ∧ N.x i j q ≠ N.x k l q := by
  by_cases v : q = N.v
  · subst q; simp [wires] at h
  by_cases u : q = N.u
  · subst q; simp [wires,v] at h
  exact ⟨u,v,by simpa only [wires,Function.update_of_ne v,Function.update_of_ne u] using h⟩

theorem occursRaw {q} (hq : q ∈ occurrences N.e) (hu : q ≠ N.u) (hv : q ≠ N.v) : q ∈ N.P.free :=
  Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr
    ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨hq,hv⟩)),hu⟩))

theorem Cross.bothOff (d : Cross N r s a b) (i : Fin 5) (j : Fin 4)
    (high : N.A 4 j = true) (xoff : N.first 4 j = false ∧ N.second 4 j = false)
    (yoff : N.first i 3 = false ∧ N.second i 3 = false)
    (cond : j = 3 ∨ N.A 4 3 = false) :
    N.first i j = false ∧ N.second i j = false := by
  by_cases base : j = 3
  · subst j; exact yoff
  have low := cond.resolve_left base
  rw [N.eval,xoff.1,xoff.2] at high
  rw [N.eval,d.empty.1,d.empty.2] at low
  obtain ⟨p,_,mv⟩ := columnMove N.ctx.ok.2.2.1 j base N.ctx.ok.2.2.2.1
  have used : ∃ q ∈ occurrences N.e, N.wires 4 3 false false q ≠ N.wires 4 j false false q := by
    by_contra h
    have eq : N.last 4 3 false false = N.last 4 j false false := by
      apply agrees
      intro q m
      by_contra z
      exact h ⟨q,m,z⟩
    exact Bool.noConfusion (low.symm.trans (eq.trans high))
  obtain ⟨q,hq,ne⟩ := used
  obtain ⟨qu,qv,nq⟩ := diffRaw ne
  have same : q = p := by
    by_contra e
    exact nq ((mv 4 q (occursRaw hq qu qv)).2 e)
  subst p
  obtain ⟨_,nf,ng⟩ := exclusive hq qu qv
  have f : N.first i j = N.first i 3 := by
    apply agrees
    intro r m
    exact ((mv i r (Multiset.mem_add.mpr (Or.inl m))).2 (by rintro rfl; contradiction)).symm
  refine ⟨f.trans yoff.1,?_⟩
  rw [←yoff.2]
  unfold second
  rw [f]
  apply agrees
  intro r m
  by_cases eq : r = N.u
  · subst r; simp
  · rw [Function.update_of_ne eq,Function.update_of_ne eq]
    have mem : r ∈ N.P.free := Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inl m),eq⟩))
    exact ((mv i r mem).2 (by rintro rfl; contradiction)).symm

end Ports.Net
