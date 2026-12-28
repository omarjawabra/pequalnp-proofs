import ResidualPool

/-! Evaluation sanity checks only. The coverage theorem does not depend on these tests. -/
open ResidualPool

#guard (pool 0 0).card == 0
#guard (pool 0 1).card == 0
#guard pool {7} 0 == {PackedProgram.raw 7}
#guard pool {7, 7} 0 == {PackedProgram.raw 7}
#guard pool {7, 7} 1 == {0, ~~~(0 : Word), ~~~(PackedProgram.raw 7)}
#guard (pool {0, 1, 7} 1).card == 34
#guard (pool {0, 1, 7, 7} 1).card == 45

example : ∀ (i : Fin 7) (r : Fin 5) (c : Fin 4),
    (ReadOnceTables.raw i).getLsbD (4*r.val+c.val) =
      decide (if i.val < 4 then i.val = r.val else i.val = 4+c.val) := by
  decide +kernel
