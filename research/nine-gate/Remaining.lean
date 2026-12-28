import CircuitPruning
import ThreeColumns

/-! Necessary conditions on any counterexample to the nine-gate bound. -/
namespace CircuitExtraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open LinkedExpressions ReadOnceTables SquareLift ThreeColumns PinLabels

def rows (A : Square) := columns (fun i j => A j i)

theorem profilesBound (A : Square) : (columns A).card ≤ 5 :=
  Finset.card_image_le.trans (by simp)

theorem richOfCounts (A : Square) (r : (rows A).card = 5) (c : (columns A).card = 4) :
    rich A := by
  classical
  let col := fun j i => A i j
  let e : columns A ≃ Fin 4 := Finset.equivFinOfCardEq c
  let v := fun k => Function.invFun col (e.symm k).val
  have eq (k : Fin 4) : col (v k) = (e.symm k).val := by
    apply Function.invFun_eq
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp (e.symm k).property
    exact ⟨j,h⟩
  have inj : Set.InjOn A (Finset.univ : Finset (Fin 5)) := by
    apply Finset.card_image_iff.mp
    simpa [rows,columns] using r
  refine ⟨id,v,?_,?_⟩
  · intro i j ne
    by_contra! same
    apply ne
    apply inj (Finset.mem_univ _) (Finset.mem_univ _)
    funext k
    let p : columns A := ⟨col k,Finset.mem_image_of_mem col (Finset.mem_univ k)⟩
    have found : col (v (e p)) = col k := by rw [eq,e.symm_apply_apply]
    exact (congrFun found i).symm.trans ((same (e p)).trans (congrFun found j))
  · intro i j ne
    by_contra! same
    apply ne
    apply e.symm.injective
    apply Subtype.ext
    rw [←eq,←eq]
    exact funext same

theorem countProfiles (A : Square) (S : Finset Nat) (pin : Fin 5 → Nat)
    (agree : ∀ j k, observe S (pin j) = observe S (pin k) → ∀ i, A i j = A i k) :
    (columns A).card ≤ S.card + 1 := by
  classical
  let col := fun j i => A i j
  let take := fun p : columns A => Function.invFun col p.val
  have eq (p : columns A) : col (take p) = p.val := by
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp p.property
    exact Function.invFun_eq ⟨j,h⟩
  have inj : Function.Injective (fun p => observe S (pin (take p))) := by
    intro p q h
    apply Subtype.ext
    rw [←eq,←eq]
    exact funext (agree _ _ h)
  simpa using Fintype.card_le_of_injective _ inj

def realizes (P : Program) (A : Square) :=
  ∀ i j, A i j = P.eval (fun p => decide (p = i.val ∨ p = 5+j.val))

theorem pinCount (P : Program) (A : Square) (value : realizes P A) :
    (rows A).card + (columns A).card ≤ P.free.toFinset.card + 2 := by
  let R := P.free.toFinset.filter (· < 5)
  let N := P.free.toFinset.filter (fun p => ¬p < 5)
  have total : R.card + N.card = P.free.toFinset.card := Finset.card_filter_add_card_filter_not _
  have wide : (rows A).card ≤ R.card + 1 := by
    apply countProfiles (fun i j => A j i) R Fin.val
    intro j k eq i
    rw [value,value]
    apply ColumnPolarity.progAgrees
    intro p hp
    by_cases h : p < 5
    · have used : p ∈ R := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hp,h⟩
      simp [seen used eq]
    · simp [show p ≠ j.val by omega,show p ≠ k.val by omega]
  have narrow : (columns A).card ≤ N.card + 1 := by
    apply countProfiles A N (fun j => 5+j.val)
    intro j k eq i
    rw [value,value]
    apply ColumnPolarity.progAgrees
    intro p hp
    by_cases h : p < 5
    · simp [show p ≠ 5+j.val by omega,show p ≠ 5+k.val by omega]
    · have used : p ∈ N := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hp,h⟩
      simp [seen used eq]
  omega

/-- A remaining large program uses eight pins with at most one extra
read, or nine pins with no extra reads. The total cost also
limits the number of negations in the program. -/
def largeProgram (A : Square) : Prop :=
  ∃ P : Program, realizes P A ∧ P.realBindings ∧ P.free.Nodup ∧
    (∀ p ∈ P.free, p < 10) ∧ (∀ w ∈ P.names, 10 ≤ w) ∧
    8 ≤ P.free.card ∧ P.free.card + P.sharing ≤ 9 ∧
    P.free.card + P.sharing + P.negations ≤ 10

theorem remaining (C : Circuit) (A : Square) (fan : FanInTwo C)
    (size : C.size ≤ 9) (rep : Represents A C) (hard : ¬RepSizeAtMost A 14) :
    ((rows A).card = 4 ∧ (columns A).card = 4) ∨
    (9 ≤ (rows A).card + (columns A).card ∧ 8 ≤ (rawPins C).card ∧ largeProgram A) := by
  have r : 4 ≤ (rows A).card :=
    Nat.lt_of_not_ge fun h => hard (eitherSide A (Or.inr h))
  have c : 4 ≤ (columns A).card :=
    Nat.lt_of_not_ge fun h => hard (eitherSide A (Or.inl h))
  by_cases both : (rows A).card = 4 ∧ (columns A).card = 4
  · exact Or.inl both
  have sum : 9 ≤ (rows A).card + (columns A).card := by omega
  have active : varying C.gates C.output := by
    rintro ⟨b,h⟩
    have eq (i j) : A i j = b :=
      (rep i j).symm.trans (h (oneEach i j) (by simp [oneEach]))
    have low : columns A ⊆ {fun _ => b} := by
      intro f hf
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_singleton.mpr (funext (fun i => eq i j))
    have one := Finset.card_le_card low
    rw [Finset.card_singleton] at one
    omega
  obtain ⟨ts,order,legal,len,_,sub,eval⟩ := prune C.gates fan {C.output} (by simpa using active)
  let D : Circuit := ⟨ts,C.output⟩
  have bound : D.size ≤ 9 := len.le.trans size
  have same : Represents A D := fun i j =>
    (eval (oneEach i j) (by simp [oneEach]) C.output (by simp)).trans (rep i j)
  have pos : D.gates.countP isNot ≠ 0 := fun zero =>
    hard ⟨D,noNot D legal zero,by omega,same⟩
  have valid : D.output < 10 + D.size := by
    change C.output < 10 + ts.length
    rw [len]
    exact inside active
  obtain ⟨P,live,nd,high,raw,vars,cost,neg,meaning⟩ := decompose D order valid
  have value : realizes P A := by
    intro i j
    exact (same i j).symm.trans ((meaning (oneEach i j) (by simp [oneEach])).symm.trans
      (ColumnPolarity.progAgrees P fun p hp => oneHot i j ⟨p,raw p hp⟩))
  have many : 8 ≤ P.free.card := by
    by_contra! small
    have low : (rawPins D).card ≤ 7 := by
      apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
      rw [←vars,Multiset.toFinset_card_of_nodup nd]
      omega
    have count := pinCount P A value
    rw [Multiset.toFinset_card_of_nodup nd] at count
    have rmax : (rows A).card ≤ 5 := profilesBound (fun i j => A j i)
    have cmax := profilesBound A
    apply hard
    apply nineGate D A legal bound same order low
    by_cases five : (rows A).card = 5
    · exact Or.inl (richOfCounts A five (by omega))
    · exact Or.inr (richOfCounts (fun i j => A j i)
        (show (columns A).card = 5 by omega) (show (rows A).card = 4 by omega))
  have subset : P.free.toFinset ⊆ rawPins C := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨sub (vars ▸ hp : p ∈ support 10 D),raw p (Multiset.mem_toFinset.mp hp)⟩
  have card := Finset.card_le_card subset
  rw [Multiset.toFinset_card_of_nodup nd] at card
  exact Or.inr ⟨sum,many.trans card,P,value,live,nd,raw,high,many,by omega,by omega⟩

#print axioms remaining
end CircuitExtraction
