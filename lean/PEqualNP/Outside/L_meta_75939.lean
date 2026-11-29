import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75939 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23354338135 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.or,  [8, 9]⟩,
        ⟨.or,  [12, 11]⟩,
        ⟨.or,  [1, 2]⟩,
        ⟨.and, [14, 13]⟩,
        ⟨.or,  [6, 8]⟩,
        ⟨.or,  [16, 10]⟩,
        ⟨.or,  [0, 5]⟩,
        ⟨.and, [18, 17]⟩,
        ⟨.or,  [0, 2]⟩,
        ⟨.and, [20, 7]⟩,
        ⟨.or,  [1, 3]⟩,
        ⟨.and, [22, 6]⟩,
        ⟨.or,  [10, 11]⟩,
        ⟨.and, [4, 24]⟩,
        ⟨.or,  [15, 19]⟩,
        ⟨.or,  [21, 23]⟩,
        ⟨.or,  [26, 27]⟩,
        ⟨.or,  [28, 25]⟩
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
