import CircuitPruning

/-! A nine-gate example with two negations, a discarded NOT operand,
and a final OR reading one nonexistent wire. -/
namespace CircuitExtraction.Example
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents SquareLift

def circuit : Circuit :=
  ⟨[⟨.not,[0,4]⟩, ⟨.not,[1]⟩, ⟨.and,[10,5]⟩, ⟨.and,[11,6]⟩,
    ⟨.and,[2,7]⟩, ⟨.or,[12,13]⟩, ⟨.or,[14,3]⟩, ⟨.or,[15,16]⟩, ⟨.or,[17,100]⟩],18⟩

def grid (i j : Fin 5) : Bool :=
  (#[2,1,7,31,3] : Array Nat)[i.val].testBit j.val

theorem exampleBound : RepSizeAtMost grid 14 := by
  have fan : FanInTwo circuit := by
    intro g hg
    simp [circuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have rows : rich grid := by
    refine ⟨id,Fin.castSucc,?_⟩
    unfold ReadOnceTables.distinctTable
    decide +kernel
  exact residual circuit grid fan (by decide) (by decide +kernel) (by decide +kernel) (Or.inl rows)

#print axioms exampleBound
end CircuitExtraction.Example
