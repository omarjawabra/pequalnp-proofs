import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80814 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51202353803 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.or,  [4, 5]⟩,
        ⟨.or,  [3, 12]⟩,
        ⟨.or,  [0, 13]⟩,
        ⟨.and, [14, 6]⟩,
        ⟨.or,  [1, 13]⟩,
        ⟨.and, [16, 11]⟩,
        ⟨.or,  [0, 1]⟩,
        ⟨.or,  [2, 12]⟩,
        ⟨.or,  [18, 19]⟩,
        ⟨.and, [20, 7]⟩,
        ⟨.or,  [2, 5]⟩,
        ⟨.and, [22, 8]⟩,
        ⟨.or,  [2, 3]⟩,
        ⟨.and, [24, 10]⟩,
        ⟨.or,  [15, 17]⟩,
        ⟨.or,  [21, 23]⟩,
        ⟨.or,  [25, 9]⟩,
        ⟨.or,  [26, 27]⟩,
        ⟨.or,  [28, 29]⟩
      ]
      output := 30 }
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, by decide⟩
  · intro j hj i hi
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
      simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi; omega
    | n + 19 => simp [C] at hj
  · decide
  · decide
