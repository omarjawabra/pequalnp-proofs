import ResidualPool

/-!
Generate the residual tables from three exact budgets. The two extra tags
7 and 8 name intermediate results. In a two-binding program, uses of 7
may be split between the second definition and the final expression.
-/
namespace ResidualOutputs

open ResidualWordCoverage ResidualPool

def budget (p q : Nat) : Bag :=
  rawDomain.val + Multiset.replicate p 7 + Multiset.replicate q 8

theorem budget_eq {M : Bag} {p q : Nat} (raw : exactInputs (rawAtoms M))
    (first : M.count 7 = p) (second : M.count 8 = q) : budget p q = M := by
  have pins : rawDomain.val = rawAtoms M := by
    rw [←raw.2]
    exact Multiset.dedup_eq_self.mpr raw.1
  unfold budget
  rw [pins]
  apply Multiset.ext.mpr
  intro i
  simp only [Multiset.count_add,rawAtoms,Multiset.count_filter,Multiset.count_replicate]
  by_cases low : i.val < 7
  · have h7 : (7 : Fin 9) ≠ i := by intro h; subst i; simp at low
    have h8 : (8 : Fin 9) ≠ i := by intro h; subst i; simp at low
    simp [low,h7,h8]
  · have last : i = 7 ∨ i = 8 := by omega
    rcases last with rfl | rfl <;> simp [first,second]

/-- Select the first component, leaving the multiset difference to the rest. -/
def split (M : Bag) (f : Bag → Bag → Finset Nat) : Finset Nat :=
  M.powerset.toFinset.biUnion fun U => f U (M-U)

theorem mem_split {M U V : Bag} {f : Bag → Bag → Finset Nat} {z : Nat}
    (total : M = U+V) (member : z ∈ f U V) : z ∈ split M f := by
  subst M
  apply Finset.mem_biUnion.mpr
  refine ⟨U, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr (le_add_right (le_refl U))), ?_⟩
  rwa [add_tsub_cancel_left]

/-- Choose a NOT count no larger than the remaining allowance. -/
def spend (k : Nat) (f : Nat → Finset Nat) : Finset Nat :=
  (Finset.range (k+1)).biUnion f

theorem mem_spend {k a z : Nat} {f : Nat → Finset Nat}
    (bound : a ≤ k) (member : z ∈ f a) : z ∈ spend k f :=
  Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), member⟩

def plain : Finset Nat :=
  spend 1 fun a => (pool (budget 0 0) a).image BitVec.toNat

def single (p : Nat) : Finset Nat :=
  split (budget p 0) fun U V =>
    if U.count 7 = 0 then
      spend 1 fun a => spend (1-a) fun b =>
        (pool U a).biUnion fun x => (pool V b).image (PackedProgram.useOne x)
    else ∅

def double : Finset Nat :=
  split (budget 2 2) fun UV W =>
    if W.count 8 = 2 then
      split UV fun U V =>
        if U.count 7 = 0 then
          spend 1 fun a => spend (1-a) fun b => spend (1-a-b) fun c =>
            (pool U a).biUnion fun x => (pool V b).biUnion fun y =>
              (pool W c).image (PackedProgram.useTwo x y)
        else ∅
    else ∅

def outputs : Finset Nat := plain ∪ (single 2 ∪ single 3) ∪ double

attribute [local irreducible] split spend budget

theorem verified (checked : ∀ z ∈ outputs, extracts z) : Verified pool := by
  refine ⟨closed, ?_, ?_, ?_⟩
  · intro U a raw left right signs x hx
    apply checked
    unfold outputs
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    unfold plain
    rw [budget_eq raw left right]
    exact mem_spend signs (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  · intro U V a b raw left right unused count signs x hx y hy
    apply checked
    unfold outputs
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    have total : budget (V.count 7) 0 = U+V := by
      apply budget_eq
      · simpa only [rawAtoms,Multiset.filter_add] using raw
      · simp [left]
      · simp [right,unused]
    have member : PackedProgram.useOne x y ∈ single (V.count 7) := by
      unfold single
      rw [total]
      refine mem_split (U := U) (V := V) rfl ?_
      rw [ite_eq_left left]
      refine mem_spend (a := a) (by omega) ?_
      refine mem_spend (a := b) (by omega) ?_
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩
    rcases count with h | h
    · exact Finset.mem_union_left _ (h ▸ member : _ ∈ single 2)
    · exact Finset.mem_union_right _ (h ▸ member : _ ∈ single 3)
  · intro U V W a b c raw left right unused first second signs x hx y hy z hz
    apply checked
    unfold outputs
    apply Finset.mem_union_right
    have total : budget 2 2 = U+V+W := by
      apply budget_eq
      · simpa only [rawAtoms,Multiset.filter_add] using raw
      · simp [left,first]
      · simp [right,unused,second]
    unfold double
    rw [total]
    refine mem_split (U := U+V) (V := W) rfl ?_
    rw [ite_eq_left second]
    refine mem_split (U := U) (V := V) rfl ?_
    rw [ite_eq_left left]
    refine mem_spend (a := a) (by omega) ?_
    refine mem_spend (a := b) (by omega) ?_
    refine mem_spend (a := c) (by omega) ?_
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩⟩

theorem coverage (checked : ∀ z ∈ outputs, extracts z) :
    ResidualProgramTables.ProgramCoverage :=
  ResidualWordCoverage.coverage (verified checked)

#print axioms coverage

end ResidualOutputs
