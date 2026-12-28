import Relabel
import ResidualCore

/-! With a comparable pair of columns, move the smaller column to 0 and
the larger to 1. Only twelve possible row words remain. -/
namespace ColumnCases

open PEqualNP.Represents ReadOnceTables

abbrev Grid := Fin 5 → Fin 4 → Bool

def rows : List Nat := [0,2,3,4,6,7,8,10,11,12,14,15]

def grid (L : List Nat) : Grid := fun i j => (L.getD i.val 0).testBit j.val

def exceptional (A : Grid) : Prop :=
  ∃ (r : Fin 5 → Fin 5) (c : Fin 4 → Fin 4), Function.Surjective r ∧ Function.Surjective c ∧
    A = fun i j => table 898915 (r i) (c j)

def conclusion (A : Grid) : Prop := RepSizeAtMost A 13 ∨ exceptional A

def good (L : List Nat) : Prop := conclusion (grid L)

theorem transport {A : Grid} (ok : conclusion A) (r : Fin 5 → Fin 5) (c : Fin 4 → Fin 4)
    (hr : Function.Surjective r) (hc : Function.Surjective c) :
    conclusion (fun i j => A (r i) (c j)) := by
  rcases ok with bound | ⟨f,g,hf,hg,rfl⟩
  · exact Or.inl ((PEqualNP.Outside.L_meta_25464 5 4 5 4 13 0 A r c hr hc).1 bound)
  · exact Or.inr ⟨f ∘ r, g ∘ c, hf.comp hr, hg.comp hc, rfl⟩

def code (x : Fin 4 → Bool) : Nat :=
  (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat

theorem codeBit (x : Fin 4 → Bool) (j : Fin 4) : (code x).testBit j.val = x j := by
  revert x j
  decide +kernel

theorem codeMem (x : Fin 4 → Bool) (h : x 0 = true → x 1 = true) : code x ∈ rows := by
  revert h x
  decide +kernel

theorem ordered (cert : ∀ L ∈ rows.sublistsLen 5, good L) (A : Grid)
    (diff : ∀ i j, i ≠ j → ∃ k, A i k ≠ A j k)
    (edge : ∀ i, A i 0 = true → A i 1 = true) : conclusion A := by
  let v (i : Fin 5) := code (A i)
  have inj : Function.Injective v := by
    intro i j e
    by_contra ne
    obtain ⟨k,hk⟩ := diff i j ne
    exact hk ((codeBit (A i) k).symm.trans ((congrArg (fun n => Nat.testBit n k.val) e).trans
      (codeBit (A j) k)))
  let S := Finset.univ.image v
  let L := rows.filter fun n => decide (n ∈ S)
  have eq : L.toFinset = S := by
    ext n
    simp only [List.mem_toFinset,L,List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact codeMem (A i) (edge i)
  have len : L.length = 5 := by
    have nd : L.Nodup := List.Nodup.filter _ (show rows.Nodup by decide)
    rw [←List.toFinset_card_of_nodup nd,eq,Finset.card_image_of_injective _ inj]
    simp
  have existsIndex (i : Fin 5) : ∃ k : Fin 5, L.getD k.val 0 = v i := by
    have h : v i ∈ L.toFinset := eq.symm ▸ (Finset.mem_image_of_mem v (Finset.mem_univ i) : v i ∈ S)
    obtain ⟨k,hk⟩ := List.get_of_mem (List.mem_toFinset.mp h)
    refine ⟨⟨k.val,by rw [←len]; exact k.isLt⟩,?_⟩
    rw [List.getD_eq_getElem _ _ k.isLt]
    exact hk
  choose r hr using existsIndex
  have ri : Function.Injective r := by
    intro i j e
    apply inj
    rw [←hr,←hr,e]
  have matrix : A = fun i j => grid L (r i) (id j) := by
    funext i j
    unfold grid
    rw [hr]
    exact (codeBit (A i) j).symm
  rw [matrix]
  exact transport (cert L (List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩))
    r id (Finite.surjective_of_injective ri) Function.surjective_id

end ColumnCases
