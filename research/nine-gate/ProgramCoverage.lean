import ExcludeOrbit

/-! The 5 by 4 residual program bound. Neither enumerating the recursive
pools nor assuming an exhaustive list of output orbits is required. -/
namespace ResidualProgramTables

open ColumnPolarity TightExpressions LinkedExpressions
open PEqualNP.Represents ReadOnceTables

theorem programCoverage : ProgramCoverage := by
  apply ColumnPolarity.coverage
  intro u v F G E label ctx inOrbit
  exact ((Ports.Net.mk u v F G E label ctx).exclude inOrbit).elim

theorem upper (P : Program) (label : Nat → Fin 7)
    (live : P.realBindings) (nd : P.free.Nodup) (sharing : P.sharing ≤ 2)
    (sign : P.negations ≤ 1) (pins : ∀ i ∈ P.free, i < 10)
    (names : ∀ i ∈ P.names, 10 ≤ i)
    (inj : Set.InjOn label (P.free.toFinset : Set Nat)) (all : P.free.toFinset.image label = Finset.univ)
    (distinct : distinctTable (programTable P label)) :
    RepSizeAtMost (programTable P label) 13 :=
  programCoverage P label live nd sharing sign pins names inj all distinct

#print axioms programCoverage
#print axioms upper

end ResidualProgramTables
