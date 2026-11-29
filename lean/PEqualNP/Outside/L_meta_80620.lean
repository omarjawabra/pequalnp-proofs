import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80620 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59474838489 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.or,  [7, 8]⟩,
        ⟨.or,  [0, 4]⟩,
        ⟨.or,  [3, 5]⟩,
        ⟨.or,  [1, 5]⟩,
        ⟨.or,  [0, 15]⟩,
        ⟨.and, [16, 6]⟩,
        ⟨.or,  [1, 14]⟩,
        ⟨.and, [18, 12]⟩,
        ⟨.or,  [1, 3]⟩,
        ⟨.or,  [13, 20]⟩,
        ⟨.and, [21, 9]⟩,
        ⟨.or,  [13, 14]⟩,
        ⟨.and, [23, 10]⟩,
        ⟨.or,  [2, 14]⟩,
        ⟨.and, [25, 11]⟩,
        ⟨.or,  [17, 19]⟩,
        ⟨.or,  [22, 24]⟩,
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
