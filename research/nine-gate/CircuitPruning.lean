import GatePruning
import CircuitBound

namespace CircuitExtraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents SquareLift

theorem orderedAppend {gs : List Gate} {g : Gate}
    (prev : Ordered 10 gs) (last : Regular (10+gs.length) g) : Ordered 10 (gs ++ [g]) := by
  intro l t r eq
  cases r using List.reverseRecOn with
  | nil =>
    obtain ⟨rfl,same⟩ := List.append_inj' eq (by simp)
    simpa using (show g = t by simpa using same) ▸ last
  | append_singleton r a =>
    rw [←List.cons_append,←List.append_assoc] at eq
    exact prev l t r (List.append_inj' eq rfl).1

theorem traceMono {s t : Finset Nat} (sub : s ⊆ t) (n : Nat) (gs : List Gate) :
    trace n gs s ⊆ trace n gs t := by
  induction gs generalizing n with
  | nil => exact sub
  | cons g gs ih =>
    have before := ih (n+1)
    simp only [trace,expand]
    split_ifs with a b
    · exact Finset.union_subset_union (Finset.erase_subset_erase _ before) (Finset.Subset.refl _)
    · exact (b (before a)).elim
    · exact fun i hi => Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨fun eq => a (eq ▸ hi),before hi⟩)
    · exact before

theorem lastSignal (gs : List Gate) (g : Gate) (p : Nat) (x : List Bool) (hx : x.length = 10) :
    signal (gs ++ [g]) p x =
      if p = 10+gs.length then gateValue gs g x else signal gs p x := by
  unfold signal
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil,appendEnv,runLength,hx]
  split
  · rename_i h
    rw [h,Function.update_self]
    rfl
  · rename_i h
    rw [Function.update_of_ne h]

/-- Keep the numbering intact. An unused gate may be filled by a copy
of input zero. Only wires whose values vary need to be preserved. -/
theorem prune (gs : List Gate) (fan : ∀ g ∈ gs, Allowed g) (s : Finset Nat)
    (live : ∀ p ∈ s, varying gs p) :
    ∃ ts : List Gate, Ordered 10 ts ∧ (∀ g ∈ ts, Allowed g) ∧ ts.length = gs.length ∧
      ts.countP isNot ≤ gs.countP isNot ∧ trace 10 ts s ⊆ trace 10 gs s ∧
      ∀ x : List Bool, x.length = 10 → ∀ p ∈ s, signal ts p x = signal gs p x := by
  induction gs using List.reverseRecOn generalizing s with
  | nil =>
    exact ⟨[],by simp [Ordered],fan,rfl,le_rfl,Finset.Subset.refl _,fun _ _ _ _ => rfl⟩
  | append_singleton gs g ih =>
    let w := 10+gs.length
    have prev : ∀ t ∈ gs, Allowed t := fun t ht => fan t (List.mem_append_left _ ht)
    have keep (p) (hp : p ∈ s) (ne : p ≠ w) : varying gs p := by
      rintro ⟨b,h⟩
      apply live p hp
      exact ⟨b,fun x hx => by rw [lastSignal gs g p x hx,ite_eq_right ne,h x hx]⟩
    have choose : ∃ h : Gate, Regular w h ∧ Allowed h ∧
        (isNot h).toNat ≤ (isNot g).toNat ∧ expand w h s ⊆ expand w g s ∧
        (∀ p ∈ expand w h s, varying gs p) ∧
        (w ∈ s → ∀ x : List Bool, x.length = 10 → ∀ y : List Bool,
          (∀ p ∈ reads h, env y p = signal gs p x) →
          h.op.eval (h.inputs.map (env y)) = gateValue gs g x) := by
      by_cases use : w ∈ s
      · have active : ¬fixedValue (gateValue gs g) := by
          rintro ⟨b,h⟩
          exact live w use ⟨b,fun x hx => by rw [lastSignal gs g w x hx,ite_eq_left rfl,h x hx]⟩
        obtain ⟨h,reg,ok,sub,vars,signs,eval⟩ := simplifyGate (fan g (by simp)) active
        refine ⟨h,reg,ok,signs,?_,?_,fun _ => eval⟩
        · simp only [expand,ite_eq_left use]
          exact Finset.union_subset_union (Finset.Subset.refl _) sub
        · intro p hp
          rw [expand,ite_eq_left use,Finset.mem_union] at hp
          rcases hp with old | new
          · exact keep p (Finset.mem_erase.mp old).2 (Finset.mem_erase.mp old).1
          · exact vars p new
      · refine ⟨⟨.and,[0]⟩,.and₁ (by unfold w; omega),by simp [Allowed],Nat.zero_le _,?_,?_,
          fun h => (use h).elim⟩
        · simp [expand,use]
        · simp only [expand,ite_eq_right use]
          exact fun p hp => keep p hp (fun eq => use (eq ▸ hp))
    obtain ⟨h,reg,ok,signs,sub,vars,eval⟩ := choose
    obtain ⟨ts,order,legal,len,num,supp,agree⟩ := ih prev _ vars
    refine ⟨ts ++ [h],orderedAppend order (by rwa [len]),?_,by simp [len],?_,?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with old | new
      · exact legal t old
      · rwa [List.mem_singleton.mp new]
    · rw [List.countP_append,List.countP_append]
      exact Nat.add_le_add num (by
        cases a : isNot h <;> cases b : isNot g <;> simp [a,b] at signs ⊢)
    · rw [traceLast,traceLast,len]
      exact supp.trans (traceMono sub _ _)
    · intro x hx p hp
      rw [lastSignal ts h p x hx,lastSignal gs g p x hx,len]
      by_cases eq : p = w
      · have use : w ∈ s := eq ▸ hp
        rw [ite_eq_left eq,ite_eq_left eq]
        apply eval use x hx (ts.foldl step x)
        intro q hq
        exact agree x hx q (by rw [expand,ite_eq_left use]; exact Finset.mem_union_right _ hq)
      · rw [ite_eq_right eq,ite_eq_right eq]
        apply agree x hx p
        unfold expand
        split
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hp⟩)
        · exact hp

theorem richChanges {A : Square} (profiles : rich A) (b : Bool)
    (eq : ∀ i j, A i j = b) : False := by
  obtain ⟨u,v,h⟩ := profiles
  obtain ⟨j,diff⟩ := h.1 0 1 (by decide)
  exact diff ((eq _ _).trans (eq _ _).symm)

/-- The seven-input residual case under the repository's full fan-in-two
convention, including constants and reads of nonexistent wires. -/
theorem residual (C : Circuit) (A : Square) (fan : FanInTwo C)
    (size : C.size ≤ 9) (rep : Represents A C)
    (pins : (rawPins C).card ≤ 7)
    (profiles : rich A ∨ rich (fun i j => A j i)) :
    RepSizeAtMost A 14 := by
  have active : varying C.gates C.output := by
    rintro ⟨b,h⟩
    have eq (i j) : A i j = b :=
      (rep i j).symm.trans (h (oneEach i j) (by simp [oneEach]))
    rcases profiles with direct | flipped
    · exact richChanges direct b eq
    · exact richChanges flipped b (fun i j => eq j i)
  obtain ⟨ts,order,legal,len,_,sub,eval⟩ := prune C.gates fan {C.output}
    (by simpa using active)
  let D : Circuit := ⟨ts,C.output⟩
  have bound : D.size ≤ 9 := len.le.trans size
  have same : Represents A D := by
    intro i j
    exact (eval (oneEach i j) (by simp [oneEach]) C.output (by simp)).trans (rep i j)
  have subPins : rawPins D ⊆ rawPins C := fun _ hp =>
    Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
  exact nineGate D A legal bound same order ((Finset.card_le_card subPins).trans pins) profiles

#print axioms prune
#print axioms residual
end CircuitExtraction
