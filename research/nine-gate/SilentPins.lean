import Cross

namespace Ports.Net
open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables ColumnPolarity

variable {N : Net} {r s : Fin 5} {a b : Fin 4}

theorem risingRow (N : Net) (i j q) : N.x i 3 q ≤ N.x i j q := by
  change input N.lab 3 i q ≤ input N.lab j i q
  rw [rowOrColumn N.lab j i q]
  exact Bool.le_iff_imp.mpr (by intro h; simp [h])

theorem risingCol (N : Net) (i j q) : N.x 4 j q ≤ N.x i j q := by
  change input N.lab j 4 q ≤ input N.lab j i q
  rw [rowOrColumn N.lab j i q]
  exact Bool.le_iff_imp.mpr (by intro h; simp [h])

theorem up {x y : Env} (h : ∀ q, x q ≤ y q) {k : Nat} {a b : Bool} (ab : a ≤ b)
    (q : Nat) : Function.update x k a q ≤ Function.update y k b q := by
  by_cases e : q = k
  · subst q; simpa using ab
  · simpa only [Function.update_of_ne e] using h q

namespace Cross

theorem empty (d : Cross N r s a b) : N.first 4 3 = false ∧ N.second 4 3 = false := by
  have low := Later.zero N.f d.f0 N.lab
  refine ⟨low,?_⟩
  have eq : Function.update (N.x 4 3) N.u (N.first 4 3) = N.x 4 3 := by
    funext q
    by_cases h : q = N.u
    · subst q; simp only [Function.update_self,first,x,low,Later.lowAtEmpty]
    · exact Function.update_of_ne h _ _
  unfold second mid
  rw [eq]
  exact Later.zero N.g d.g0 N.lab

theorem rises (d : Cross N r s a b) {i j k l} (h : ∀ q, N.x i j q ≤ N.x k l q) :
    N.first i j ≤ N.first k l ∧ N.second i j ≤ N.second k l := by
  have f : N.first i j ≤ N.first k l := mono N.f d.f0 (fun q _ => h q)
  exact ⟨f,mono N.g d.g0 (fun q _ => up h f q)⟩

theorem rowOff (d : Cross N r s a b) (i : Fin 5) (low : N.A i 3 = false) :
    N.first i 3 = false ∧ N.second i 3 = false := by
  by_cases base : i = 4
  · subst i; exact d.empty
  obtain ⟨p,hp,mv⟩ := RowPolarity.rowMove N.ctx.ok.2.2.1 i base N.ctx.ok.2.2.2.1
  have noF : N.first i 3 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have part : p ∈ occurrences N.f := by
      by_contra out
      have eq : N.first 4 3 = N.first i 3 :=
        agrees N.f fun q m => (mv 3 q (Multiset.mem_add.mpr (Or.inl m))).2
          (by rintro rfl; contradiction)
      exact Bool.noConfusion (d.empty.1.symm.trans (eq.trans h))
    have step : N.viaF i 3 4 3 := liftF part (fun q m => (mv 3 q m).2) h
    exact Bool.noConfusion (low.symm.trans ((throughF step).trans
      ((throughF (d.fc 4)).symm.trans d.pattern.1)))
  refine ⟨noF,Bool.eq_false_iff.mpr ?_⟩
  intro h
  have part : p ∈ occurrences N.g ∧ p ≠ N.u := by
    by_contra out
    have eq : N.second 4 3 = N.second i 3 := by
      unfold second
      rw [noF,d.empty.1]
      apply agrees
      intro q m
      by_cases e : q = N.u
      · subst q; simp
      · rw [Function.update_of_ne e,Function.update_of_ne e]
        exact (mv 3 q (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inl m),e⟩)))).2
            (by rintro rfl; exact out ⟨m,e⟩)
    exact Bool.noConfusion (d.empty.2.symm.trans (eq.trans h))
  have out : p ∉ occurrences N.f := fun m =>
    Multiset.disjoint_left.mp (Multiset.nodup_add.mp N.ctx.ok.1).2.2 m
      (Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inl part.1),part.2⟩)
  have step : N.viaG i 3 4 3 :=
    liftG part.1 (tailSingle N.ctx.ok.1 hp out) (fun q m => (mv 3 q m).2) h
      (noF.trans d.empty.1.symm)
  exact Bool.noConfusion (low.symm.trans ((throughG step).trans
    ((throughG (d.gc 4)).symm.trans d.pattern.2.1)))

theorem colOff (d : Cross N r s a b) (i : Fin 5) (j : Fin 4)
    (low : N.A i j = false) (ha : N.A i a = true) (hb : N.A i b = true) :
    N.first 4 j = false ∧ N.second 4 j = false := by
  by_cases base : j = 3
  · subst j; exact d.empty
  obtain ⟨p,hp,mv⟩ := columnMove N.ctx.ok.2.2.1 j base N.ctx.ok.2.2.2.1
  have noF : N.first 4 j = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have part : p ∈ occurrences N.f := by
      by_contra out
      have eq : N.first 4 3 = N.first 4 j :=
        agrees N.f fun q m => (mv 4 q (Multiset.mem_add.mpr (Or.inl m))).2
          (by rintro rfl; contradiction)
      exact Bool.noConfusion (d.empty.1.symm.trans (eq.trans h))
    have step : N.viaF i j i 3 := liftF part (fun q m => (mv i q m).2)
      (Bool.le_iff_imp.mp (d.rises (N.risingCol i j)).1 h)
    exact Bool.noConfusion (low.symm.trans ((throughF step).trans
      ((throughF (d.fc i)).symm.trans ha)))
  refine ⟨noF,Bool.eq_false_iff.mpr ?_⟩
  intro h
  have part : p ∈ occurrences N.g ∧ p ≠ N.u := by
    by_contra out
    have eq : N.second 4 3 = N.second 4 j := by
      unfold second
      rw [noF,d.empty.1]
      apply agrees
      intro q m
      by_cases e : q = N.u
      · subst q; simp
      · rw [Function.update_of_ne e,Function.update_of_ne e]
        exact (mv 4 q (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inl m),e⟩)))).2
            (by rintro rfl; exact out ⟨m,e⟩)
    exact Bool.noConfusion (d.empty.2.symm.trans (eq.trans h))
  have out : p ∉ occurrences N.f := fun m =>
    Multiset.disjoint_left.mp (Multiset.nodup_add.mp N.ctx.ok.1).2.2 m
      (Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inl part.1),part.2⟩)
  have same : N.first i 3 = N.first i j :=
    agrees N.f fun q m => (mv i q (Multiset.mem_add.mpr (Or.inl m))).2
      (by rintro rfl; contradiction)
  have step : N.viaG i j i 3 :=
    liftG part.1 (tailSingle N.ctx.ok.1 hp out) (fun q m => (mv i q m).2)
      (Bool.le_iff_imp.mp (d.rises (N.risingCol i j)).2 h) same.symm
  exact Bool.noConfusion (low.symm.trans ((throughG step).trans
    ((throughG (d.gc i)).symm.trans hb)))

end Cross
end Ports.Net
