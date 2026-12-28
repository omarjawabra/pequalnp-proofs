import CircuitExtraction
import PinLabels
import SingleUnrestricted

/-! The residual bound stated directly for circuits on the square one-hot promise. -/
namespace CircuitExtraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open LinkedExpressions ReadOnceTables SquareLift

/-- Discard unresolved indices. They are out-of-range reads, not raw inputs. -/
def rawPins (C : Circuit) := (support 10 C).filter (· < 10)

/-- Five rows and four columns can be selected with all profiles distinct. -/
def rich (A : Square) : Prop :=
  ∃ (u : Fin 5 → Fin 5) (v : Fin 4 → Fin 5), distinctTable (fun i j => A (u i) (v j))

theorem programBound (P : Program) (A : Square) (row col : Fin 5 → Nat)
    (apart : ∀ i j, row i ≠ col j)
    (value : ∀ i j, A i j = P.eval (fun p => decide (p = row i ∨ p = col j)))
    (profiles : rich A) (live : P.realBindings) (nd : P.free.Nodup)
    (high : ∀ i ∈ P.names, 10 ≤ i) (raw : ∀ i ∈ P.free, i < 10)
    (small : P.free.toFinset.card ≤ 7) (budget : P.free.card + P.sharing ≤ 9)
    (total : P.free.card + P.sharing + P.negations ≤ 10) : RepSizeAtMost A 14 := by
  obtain ⟨u,v,diff⟩ := profiles
  obtain ⟨l,f,g,seven,inj,all,hf,hg,distinct,factor⟩ :=
    PinLabels.compress P A row col apart value small u v diff
  rw [Multiset.toFinset_card_of_nodup nd] at seven
  have short : RepSizeAtMost (ResidualProgramTables.programTable P l) 13 := by
    by_cases neg : P.negations ≤ 1
    · exact ResidualProgramTables.upper P l live nd (by omega) neg raw high inj all distinct
    · exact ColumnPolarity.lowSharing P l live nd (by omega) inj all distinct
  have bound := (PEqualNP.Outside.L_meta_25464 5 5 5 4 13 0 _ f g hf hg).1 short
  rwa [show A = _ from (funext (fun i => funext (factor i))).symm]

theorem oneHot : ∀ (i j : Fin 5) (p : Fin 10),
    env (oneEach i j) p.val = decide (p.val = i.val ∨ p.val = 5+j.val) := by decide +kernel

theorem noNot (C : Circuit) (fan : FanInTwo C) (zero : C.gates.countP isNot = 0) :
    Monotone2 C := by
  intro g hg
  obtain ⟨op,len⟩ := fan g hg
  have skip := List.countP_eq_zero.mp zero g hg
  refine ⟨?_,len⟩
  rcases op with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · change g.op = .not at h
    simp [isNot,h] at skip

/-- In either orientation, seven reachable inputs
are enough for the distinct-profile residual case. -/
theorem nineGate (C : Circuit) (A : Square) (fan : FanInTwo C)
    (size : C.size ≤ 9) (rep : Represents A C)
    (ordered : Ordered 10 C.gates) (pins : (rawPins C).card ≤ 7)
    (profiles : rich A ∨ rich (fun i j => A j i)) :
    RepSizeAtMost A 14 := by
  by_cases zero : C.gates.countP isNot = 0
  · exact ⟨C,noNot C fan zero,by omega,rep⟩
  by_cases valid : C.output < 10+C.size
  · obtain ⟨P,live,nd,high,raw,vars,cost,neg,meaning⟩ := decompose C ordered valid
    have small : P.free.toFinset.card ≤ 7 := by
      refine (Finset.card_le_card ?_).trans pins
      intro i hi
      exact Finset.mem_filter.mpr ⟨vars ▸ hi,raw i (Multiset.mem_toFinset.mp hi)⟩
    have budget : P.free.card + P.sharing ≤ 9 := by omega
    have value (i j : Fin 5) :
        A i j = P.eval (fun p => decide (p = i.val ∨ p = 5+j.val)) := by
      rw [←rep i j,←meaning (oneEach i j) (by simp [oneEach])]
      apply ColumnPolarity.progAgrees
      exact fun p hp => oneHot i j ⟨p,raw p hp⟩
    rcases profiles with direct | flipped
    · exact programBound P A Fin.val (fun j => 5+j.val) (by intro i j; omega)
        value direct live nd high raw small budget (by omega)
    · apply transpose (A := fun i j => A j i)
      refine programBound P _ (fun i => 5+i.val) Fin.val (by intro i j; omega)
        ?_ flipped live nd high raw small budget (by omega)
      intro i j
      simpa only [or_comm] using value j i
  · refine ⟨⟨[],10⟩,by simp [Monotone2],by decide,?_⟩
    intro i j
    have len : (oneEach i j).length = 10 := by simp [oneEach]
    rw [←rep i j]
    change (oneEach i j).getD 10 false =
      (C.gates.foldl step (oneEach i j)).getD C.output false
    rw [List.getD_eq_default _ _ len.le,List.getD_eq_default _ _ (by
      rw [runLength,len]; exact Nat.le_of_not_lt valid)]

#print axioms nineGate
end CircuitExtraction
