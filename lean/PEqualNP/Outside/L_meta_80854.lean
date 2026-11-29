import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80854 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27892415889 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.or,  [7, 8]⟩,
        ⟨.or,  [0, 5]⟩,
        ⟨.or,  [1, 4]⟩,
        ⟨.or,  [2, 3]⟩,
        ⟨.or,  [13, 15]⟩,
        ⟨.and, [16, 6]⟩,
        ⟨.or,  [14, 2]⟩,
        ⟨.and, [18, 12]⟩,
        ⟨.or,  [13, 14]⟩,
        ⟨.and, [20, 10]⟩,
        ⟨.or,  [14, 3]⟩,
        ⟨.and, [22, 11]⟩,
        ⟨.or,  [4, 5]⟩,
        ⟨.and, [24, 9]⟩,
        ⟨.or,  [17, 19]⟩,
        ⟨.or,  [21, 23]⟩,
        ⟨.or,  [25, 26]⟩,
        ⟨.or,  [27, 28]⟩
      ]
      output := 29 }
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, by decide⟩
  · intro j hj i hi
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 =>
      simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi; omega
    | n + 18 => simp [C] at hj
  · decide
  · decide
