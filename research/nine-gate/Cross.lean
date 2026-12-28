import Ports

namespace Ports.Net
open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables ColumnPolarity
variable {N : Net}

theorem atMost {α : Type} {P Q : α → Prop} (i j : α) (ne : i ≠ j)
    (a : P i ∨ Q i) (b : P j ∨ Q j)
    (p : ∀ i j, P i → P j → i = j) (q : ∀ i j, Q i → Q j → i = j) :
    (P i ∧ Q j) ∨ (P j ∧ Q i) := by
  rcases a with x | x <;> rcases b with y | y
  · exact (ne (p _ _ x y)).elim
  · exact Or.inl ⟨x,y⟩
  · exact Or.inr ⟨y,x⟩
  · exact (ne (q _ _ x y)).elim

theorem frEq (i j : Fin 5) (h : N.FR i) (k : N.FR j) : i = j := by
  by_contra ne
  obtain ⟨l,d⟩ := N.ctx.ok.2.2.2.2.1 i j ne
  exact d ((throughF (h l)).trans (throughF (k l)).symm)
theorem grEq (i j : Fin 5) (h : N.GR i) (k : N.GR j) : i = j := by
  by_contra ne
  obtain ⟨l,d⟩ := N.ctx.ok.2.2.2.2.1 i j ne
  exact d ((throughG (h l)).trans (throughG (k l)).symm)
theorem fcEq (i j : Fin 4) (h : N.FC i) (k : N.FC j) : i = j := by
  by_contra ne
  obtain ⟨l,d⟩ := N.ctx.ok.2.2.2.2.2 i j ne
  exact d ((throughF (h l)).trans (throughF (k l)).symm)
theorem gcEq (i j : Fin 4) (h : N.GC i) (k : N.GC j) : i = j := by
  by_contra ne
  obtain ⟨l,d⟩ := N.ctx.ok.2.2.2.2.2 i j ne
  exact d ((throughG (h l)).trans (throughG (k l)).symm)

structure Cross (N : Net) (r s : Fin 5) (a b : Fin 4) : Prop where
  fr : N.FR r
  gr : N.GR s
  fc : N.FC a
  gc : N.GC b
  f0 : N.f.negations = 0
  g0 : N.g.negations = 0
  e1 : N.e.negations = 1
  pattern : Orbit.pattern N.A 4 r 3 a b

theorem core {r s : Fin 5} {a b : Fin 4} (fr : N.FR r) (gr : N.GR s) (fc : N.FC a) (gc : N.GC b) :
    Orbit.core N.A 4 r s 3 a b := by
  unfold Orbit.core
  refine ⟨(throughF (fr 3)).trans (throughF (fc 4)).symm,?_,
    (throughG (gr 3)).trans (throughG (gc 4)).symm,?_,?_⟩
  · rw [throughF (fr a),throughF (fc 4),(fc 4).2.2,(fc 4).2.1]
  · rw [throughG (gr b),throughG (gc 4),(gc 4).2.2,(gc 4).2.1]
  · rw [throughG (gc r),throughG (gr a),(fr 3).2.2,(fc 4).2.2,(fr 3).1,(fc 4).1]

theorem cross (e : exceptional N.A) : ∃ r s a b, Cross N r s a b := by
  obtain ⟨i,j,ne,ni,nj⟩ := Orbit.moveCols e
  let B (a : Fin 4) := N.GC a ∧ N.f.negations = 0 ∧ N.g.negations = 0 ∧ N.e.negations = 1
  have pair : ∃ a b, a ≠ b ∧ ¬Orbit.cc N.A 3 a ∧ ¬Orbit.cc N.A 3 b ∧ N.FC a ∧ B b := by
    rcases atMost (P := N.FC) (Q := B) i j ne (N.classifiedCol i ni) (N.classifiedCol j nj)
        fcEq (fun _ _ h k => gcEq _ _ h.1 k.1) with h | h
    · exact ⟨i,j,ne,ni,nj,h⟩
    · exact ⟨j,i,Ne.symm ne,nj,ni,h⟩
  obtain ⟨a,b,ab,na,nb,fa,gb,f0,g0,e1⟩ := pair
  obtain ⟨k,l,kl,nk,nl⟩ := Orbit.moveRows e
  have rows : ∃ r s, r ≠ s ∧ ¬Orbit.rc N.A 4 r ∧ ¬Orbit.rc N.A 4 s ∧ N.FR r ∧ N.GR s := by
    rcases atMost k l kl (N.classifiedRow k nk f0) (N.classifiedRow l nl f0) frEq grEq with h | h
    · exact ⟨k,l,kl,nk,nl,h⟩
    · exact ⟨l,k,Ne.symm kl,nl,nk,h⟩
  obtain ⟨r,s,rs,nr,ns,fr,gs⟩ := rows
  refine ⟨r,s,a,b,fr,gs,fa,gb,f0,g0,e1,?_⟩
  apply Orbit.necessary e rs nr ns ab na nb _ _ (core fr gs fa gb)
  · intro t n
    exact (N.classifiedRow t n f0).imp (fun h => frEq _ _ h fr) (fun h => grEq _ _ h gs)
  · intro t n
    exact (N.classifiedCol t n).imp (fun h => fcEq _ _ h fa) (fun h => gcEq _ _ h.1 gb)

#print axioms cross
end Ports.Net
