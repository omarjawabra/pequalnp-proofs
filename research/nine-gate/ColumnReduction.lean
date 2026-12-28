import ColumnCases

namespace ColumnCases

open ReadOnceTables PEqualNP.Represents

def comparable (A : Grid) : Prop :=
  ∃ a b, a ≠ b ∧ ∀ i, A i a = true → A i b = true

/-- Relabel a comparable column pair and reduce to the twelve possible row words. -/
theorem reduce (cert : ∀ L ∈ rows.sublistsLen 5, good L)
    (A : Grid) (diff : distinctTable A) (cols : comparable A) : conclusion A := by
  obtain ⟨a,b,ne,le⟩ := cols
  let p := Equiv.swap (0 : Fin 4) a
  have p0 : p 0 = a := Equiv.swap_apply_left _ _
  have h : (0 : Fin 4) ≠ p.symm b := by
    intro eq
    apply ne
    rw [←p0,eq,Equiv.apply_symm_apply]
  let q := Equiv.swap (1 : Fin 4) (p.symm b)
  let f := q.trans p
  have f0 : f 0 = a := by
    change p (Equiv.swap 1 (p.symm b) 0) = a
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) h,p0]
  have f1 : f 1 = b := by
    change p (Equiv.swap 1 (p.symm b) 1) = b
    rw [Equiv.swap_apply_left,Equiv.apply_symm_apply]
  let B : Grid := fun i j => A i (f j)
  have sep : ∀ i j, i ≠ j → ∃ k, B i k ≠ B j k := by
    intro i j hij
    obtain ⟨k,d⟩ := diff.1 i j hij
    exact ⟨f.symm k, by simpa only [B,Equiv.apply_symm_apply] using d⟩
  have edge : ∀ i, B i 0 = true → B i 1 = true := by
    simpa only [B,f0,f1] using le
  have back := transport (ordered cert B sep edge) id f.symm Function.surjective_id f.symm.surjective
  simpa only [B,id_eq,Equiv.apply_symm_apply] using back

#print axioms reduce

end ColumnCases
