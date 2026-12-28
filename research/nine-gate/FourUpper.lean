import FourTerms

namespace FourMasks
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open SquareLift ColumnCases

/-- On one-hot inputs, two distinct indices are active in the four
row-or-column signals precisely when the two indices differ. -/
def unequal : Circuit :=
  ⟨[⟨.or,[0,4]⟩,⟨.or,[1,5]⟩,⟨.or,[2,6]⟩,⟨.or,[3,7]⟩,
     ⟨.and,[8,9]⟩,⟨.and,[10,11]⟩,⟨.or,[8,9]⟩,⟨.or,[10,11]⟩,
     ⟨.and,[14,15]⟩,⟨.or,[12,13]⟩,⟨.or,[16,17]⟩],18⟩

theorem tripleBound (A : Table) (inj : Function.Injective A)
    (all : ∀ i, code (A i) ∈ triples) : RepSizeAtMost A 12 := by
  have witness : RepSizeAtMost (fun i j : Fin 4 => decide (i ≠ j)) 12 :=
    ⟨unequal,by simp [Monotone2,unequal],by decide,by decide +kernel⟩
  have lookup : ∀ x : Fin 4 → Bool, code x ∈ triples →
      ∃ k : Fin 4, ∀ j, x j = decide (k ≠ j) := by decide +kernel
  choose r h using fun i => lookup (A i) (all i)
  have ri : Function.Injective r := by
    intro i j eq
    apply inj
    funext k
    rw [h,h,eq]
  have eq : A = fun i j => decide (r i ≠ j) := funext fun i => funext (h i)
  rw [eq]
  exact (PEqualNP.Outside.L_meta_25464 4 4 4 4 12 0 _ r id (Finite.surjective_of_injective ri)
    Function.surjective_id).1 witness

theorem initial (ops : List Op) {m : Nat} (h : m ∈ [1,2,4,8]) : m ∈ masks ops := by
  suffices ∀ xs, m ∈ xs → m ∈ ops.foldl merge xs from this _ h
  induction ops with
  | nil => exact fun _ h => h
  | cons p ops ih =>
    intro xs hx
    exact ih (merge xs p) (List.mem_append_left _ hx)

/-- Include mask 3 when padding a short list, so the exceptional
four-triple case can occur only if all four triples were required. -/
theorem pad (S : Finset Nat) (sub : S ⊆ hard.toFinset) (cap : S.card ≤ 4) :
    S = triples.toFinset ∨ ∃ ops, ops.length = 5 ∧ ∀ m ∈ S, m ∈ masks ops := by
  let T := if S.card = 4 then S else insert 3 S
  have st : S ⊆ T := by unfold T; split <;> simp
  have th : T ⊆ hard.toFinset := by
    unfold T
    split
    · exact sub
    · exact Finset.insert_subset (by decide) sub
  have limit : T.card ≤ 4 := by
    unfold T
    split
    · exact cap
    · have h := Finset.card_insert_le 3 S
      omega
  obtain ⟨U,tu,uh,size⟩ := Finset.exists_subsuperset_card_eq th limit (by decide)
  let L := hard.filter fun m => decide (m ∈ U)
  have eq : L.toFinset = U := by
    ext m
    simp only [L,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (uh h),h⟩⟩
  have length : L.length = 4 := by
    have nd : L.Nodup := List.Nodup.filter _ (show hard.Nodup by decide)
    rw [←List.toFinset_card_of_nodup nd,eq,size]
  have su := st.trans tu
  rcases catalog L (List.mem_sublistsLen.mpr ⟨List.filter_sublist,length⟩) with special | ⟨p,hp,ok⟩
  · left
    rw [special] at eq
    rw [eq]
    by_cases full : S.card = 4
    · exact Finset.eq_of_subset_of_card_le su (by omega)
    · have hit : 3 ∈ T := by simp [T,full]
      have no : 3 ∉ triples.toFinset := by decide
      exact (no (eq.symm ▸ tu hit)).elim
  · exact Or.inr ⟨p,hp,fun m hm => ok m (List.mem_toFinset.mp (eq.symm ▸ su hm))⟩

theorem upper (A : Table) (inj : Function.Injective A) : RepSizeAtMost A 12 := by
  let U := Finset.univ.image (fun i => code (A i))
  let S := U.filter (· ∈ hard)
  have four : U.card ≤ 4 := Finset.card_image_le.trans (by simp)
  have sub : S ⊆ hard.toFinset := fun _ h => List.mem_toFinset.mpr (Finset.mem_filter.mp h).2
  have su : S ⊆ U := Finset.filter_subset _ _
  have member (i) : code (A i) ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rcases pad S sub ((Finset.card_le_card su).trans four) with eq | ⟨ops,len,ok⟩
  · apply tripleBound A inj
    have same : S = U := Finset.eq_of_subset_of_card_le su (by
      rw [eq]; exact four.trans (by decide))
    intro i
    apply List.mem_toFinset.mp
    rw [←eq,same]
    exact member i
  · apply build A ops len
    intro i
    have forms : ∀ x : Fin 4 → Bool, code x = 0 ∨ code x = 15 ∨
        code x ∈ [1,2,4,8] ∨ code x ∈ hard := by decide +kernel
    rcases forms (A i) with empty | full | one | many
    · exact Or.inl empty
    · exact Or.inr (Or.inl full)
    · exact Or.inr (Or.inr (initial ops one))
    · exact Or.inr (Or.inr (ok _ (Finset.mem_filter.mpr ⟨member i,many⟩)))

#print axioms upper
end FourMasks
