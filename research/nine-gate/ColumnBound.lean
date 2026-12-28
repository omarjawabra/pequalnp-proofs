import ColumnCatalog
import ColumnReduction
import ResidualWordCoverage

namespace ColumnCases

open ReadOnceTables PEqualNP.Represents ResidualProgramTables

/-- Up to relabeling, a single table remains after imposing a comparable column pair. -/
theorem bound (A : Grid) (diff : distinctTable A) (cols : comparable A)
    (other : ¬ exceptional A) : RepSizeAtMost A 13 :=
  (reduce catalog A diff cols).resolve_right other

/-- A sufficient structural condition on the remaining seven-pin programs. -/
def structural (A : Grid) : Prop := comparable A ∧ ¬ exceptional A

theorem coverage (structureProof : ∀ (P : LinkedExpressions.Program) (label : Nat → Fin 7),
    P.realBindings → P.free.Nodup → P.sharing ≤ 2 → P.negations ≤ 1 →
    (∀ i ∈ P.free, i < 10) → (∀ i ∈ P.names, 10 ≤ i) →
    Set.InjOn label (P.free.toFinset : Set Nat) →
    P.free.toFinset.image label = Finset.univ →
    distinctTable (programTable P label) → structural (programTable P label)) : ProgramCoverage := by
  intro P label live nd budget sign raw tags inj all diff
  obtain ⟨cols,other⟩ := structureProof P label live nd budget sign raw tags inj all diff
  exact bound _ diff cols other

#print axioms bound
#print axioms coverage

end ColumnCases
