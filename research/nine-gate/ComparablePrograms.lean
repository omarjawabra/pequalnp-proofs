import BindingResponse

namespace ColumnPolarity
open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables
open PEqualNP.Represents

variable {u v : Nat} {F G E : Expression} {label : Nat → Fin 7}

theorem laterUnique {a b : Fin 4} {p q : Nat}
    (x : Later u v F G E label a p) (y : Later u v F G E label b q) : a = b := by
  by_contra ne
  obtain ⟨i,d⟩ := x.ok.2.2.2.2.2 a b ne
  apply d
  have eqA := restOnly x.once x.part (x := state u F label 3 i) (y := state u F label a i)
    (fun r h => (x.vary i r h).2) (x.active i).symm
  have eqB := restOnly y.once y.part (x := state u F label 3 i) (y := state u F label b i)
    (fun r h => (y.vary i r h).2) (y.active i).symm
  exact eqA.symm.trans eqB

/-- Among three explicit columns, incomparable columns must belong to
different bindings. There are only two bindings. -/
theorem comparableTwo (d : Context u v F G E label) :
    comparable (programTable (two u v F G E) label) := by
  by_contra none
  let A := programTable (two u v F G E) label
  have bad (a : Fin 4) (ne : a ≠ 3) : ¬chain A a := fun h => none (comparableOfChain A a ne h)
  obtain ⟨p,hp,va⟩ := columnMove d.ok.2.2.1 0 (by decide) d.ok.2.2.2.1
  obtain ⟨q,hq,vb⟩ := columnMove d.ok.2.2.1 1 (by decide) d.ok.2.2.2.1
  obtain ⟨r,hr,vc⟩ := columnMove d.ok.2.2.1 2 (by decide) d.ok.2.2.2.1
  have na := bad 0 (by decide)
  have nb := bad 1 (by decide)
  have nc := bad 2 (by decide)
  have la (h : p ∉ occurrences F) : Later u v F G E label 0 p := ⟨d,hp,h,va,na⟩
  have lb (h : q ∉ occurrences F) : Later u v F G E label 1 q := ⟨d,hq,h,vb,nb⟩
  have lc (h : r ∉ occurrences F) : Later u v F G E label 2 r := ⟨d,hr,h,vc,nc⟩
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n02 : (0 : Fin 4) ≠ 2 := by decide
  have n12 : (1 : Fin 4) ≠ 2 := by decide
  by_cases a : p ∈ occurrences F
  · have sign := firstSign d.ok a va na
    by_cases b : q ∈ occurrences F
    · exact n01 (firstUnique d.ok sign a b va vb na nb)
    by_cases c : r ∈ occurrences F
    · exact n02 (firstUnique d.ok sign a c va vc na nc)
    exact n12 (laterUnique (lb b) (lc c))
  · by_cases b : q ∈ occurrences F
    · by_cases c : r ∈ occurrences F
      · exact n12 (firstUnique d.ok (firstSign d.ok b vb nb) b c vb vc nb nc)
      exact n02 (laterUnique (la a) (lc c))
    exact n01 (laterUnique (la a) (lb b))

/-- The only unclosed case is a two-binding program whose table is in
the exceptional orbit. Any proof of the displayed hypothesis suffices. -/
def exceptionalCase : Prop :=
  ∀ (u v : Nat) (F G E : Expression) (label : Nat → Fin 7),
    Context u v F G E label → exceptional (programTable (two u v F G E) label) →
    RepSizeAtMost (programTable (two u v F G E) label) 13

theorem coverage (finish : exceptionalCase) : ProgramCoverage := by
  intro P label live nd budget signs rawBound tagBound inj all diff
  have ok : ready P label := ⟨nd,signs,inj,all,diff⟩
  rcases ProgramShapes.classify P live budget with ⟨E,rfl⟩ |
    ⟨u,F,E,rfl,_⟩ | ⟨u,v,F,G,E,rfl,_,_,_⟩
  · have h := plain E label ok
    exact bound _ diff h.1 h.2
  · have h := single u F E label ok
    exact bound _ diff h.1 h.2
  · have d : Context u v F G E label := ⟨ok,live,budget,rawBound,tagBound u (by simp [Program.names])⟩
    rcases reduce catalog _ diff (comparableTwo d) with h | h
    · exact h
    · exact finish u v F G E label d h

#print axioms comparableTwo
#print axioms coverage

end ColumnPolarity
