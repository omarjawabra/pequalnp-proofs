import ResidualWordCoverage

/-!
The pool for an exact multiset of input occurrences and exact NOT count.
Each binary split spends both budgets across the two children. A NOT spends
one unit and preserves the input multiset. Empty expressions are excluded.
-/
namespace ResidualPool

open ResidualWordCoverage

abbrev Bag := Multiset (Fin 9)
abbrev Word := BitVec 80

def leaves (M : Bag) (k : Nat) : Finset Word :=
  if M.card = 1 ∧ k = 0 then M.toFinset.image PackedProgram.raw else ∅

def combine (A B : Finset Word) : Finset Word :=
  A.biUnion fun x => B.biUnion fun y => {x &&& y, x ||| y}

def pool (M : Bag) (k : Nat) : Finset Word :=
  if M.card = 0 then ∅ else
  leaves M k ∪
  (if _h : 0 < k then (pool M (k-1)).image (fun x => ~~~x) else ∅) ∪
  M.powerset.toFinset.biUnion fun S =>
    (Finset.range (k+1)).biUnion fun a =>
      if _h : S.card + a < M.card + k ∧ (M-S).card + (k-a) < M.card + k then
        combine (pool S a) (pool (M-S) (k-a))
      else ∅
termination_by M.card + k
decreasing_by all_goals omega

theorem positive {M : Bag} {k : Nat} {x : Word} (hx : x ∈ pool M k) : 0 < M.card := by
  by_contra! h
  rw [pool, ite_eq_left (Nat.eq_zero_of_le_zero h)] at hx
  exact Finset.notMem_empty x hx

theorem closed : OccurrencePool.Closed PackedProgram.raw admitted pool := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [pool, ite_eq_right (by simp)]
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    simp [leaves]
  · intro S T a b _ _ x hx y hy
    have sx := positive hx
    have sy := positive hy
    have pos : (S+T).card ≠ 0 := by rw [Multiset.card_add]; omega
    have step : S.card + a < (S+T).card + (a+b) ∧
        (S+T-S).card + (a+b-a) < (S+T).card + (a+b) := by
      rw [add_tsub_cancel_left, Multiset.card_add]
      omega
    have lift (z : Word) (hz : z ∈ ({x &&& y, x ||| y} : Finset Word)) :
        z ∈ pool (S+T) (a+b) := by
      rw [pool, ite_eq_right pos]
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨S, Multiset.mem_toFinset.mpr
        (Multiset.mem_powerset.mpr (le_add_right (le_refl S))), ?_⟩
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), ?_⟩
      rw [dite_eq_left step, add_tsub_cancel_left, Nat.add_sub_cancel_left]
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr ⟨y, hy, hz⟩⟩
    exact ⟨lift _ (by simp), lift _ (by simp)⟩
  · intro S k _ _ x hx
    rw [pool, ite_eq_right (positive hx).ne']
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    rw [dite_eq_left (Nat.succ_pos k), Nat.add_sub_cancel]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

#print axioms closed

end ResidualPool
