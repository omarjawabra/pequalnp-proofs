import SquareLift

/-! A single binding allows arbitrary negation placement. Compare the
output expression's two values at each row with its two values at the
implicit row. -/
namespace ColumnPolarity
open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables

namespace OneWire

def H (w : Nat) (E : Expression) (label : Nat → Fin 7) (i : Fin 5) (b : Bool) :=
  E.eval (Function.update (input label 3 i) w b)

variable {w : Nat} {F E : Expression} {label : Nat → Fin 7}

abbrev one (w : Nat) (F E : Expression) := Program.bind w F (.output E)

theorem rowDichotomy (nd : (one w F E).free.Nodup)
    (inj : Set.InjOn label ((one w F E).free.toFinset : Set Nat))
    (all : (one w F E).free.toFinset.image label = Finset.univ) (i : Fin 5) :
    H w E label 4 = H w E label i ∨
      (Ordered (H w E label 4) (H w E label i) ∧
        ∀ j, F.eval (input label j 4) = F.eval (input label j i)) := by
  by_cases eq : i = 4
  · exact Or.inl (by rw [eq])
  obtain ⟨p,hp,vary⟩ := RowPolarity.rowMove inj i eq all
  by_cases part : p ∈ occurrences F
  · left
    funext b
    exact firstOnly nd part (x := input label 3 4) (y := input label 3 i)
      (fun q h => (vary 3 q h).2) (rfl : b = b)
  right
  constructor
  · apply unate E p (tailSingle nd hp part).le
      (x := fun b => Function.update (input label 3 4) w b)
      (y := fun b => Function.update (input label 3 i) w b)
    intro b q h
    by_cases ne : q = w
    · subst q; simp
    dsimp only
    rw [Function.update_of_ne ne,Function.update_of_ne ne]
    exact vary 3 q (Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨h,ne⟩)))
  · intro j
    apply agrees
    intro q h
    exact (vary j q (Multiset.mem_add.mpr (Or.inl h))).2 (by rintro rfl; contradiction)

theorem sameDirection (f g : Bool → Bool) (h : Ordered f g)
    (ne : f false ≠ f true) (a b : Bool) (le : a ≤ b) :
    (f false = false → g a ≤ g b) ∧ (f false = true → g b ≤ g a) := by
  have chk : ∀ s t u v : Bool, (s ≤ u ∧ t ≤ v ∨ u ≤ s ∧ v ≤ t) →
      s ≠ t → (s = false → u ≤ v) ∧ (s = true → v ≤ u) := by decide
  cases a <;> cases b
  · simp
  · apply chk _ _ _ _ _ ne
    exact h.imp (fun k => ⟨k false,k true⟩) (fun k => ⟨k false,k true⟩)
  · contradiction
  · simp

theorem orderedResponse (f : Fin 5 → Bool → Bool)
    (ord : ∀ i, Ordered (f 4) (f i)) (ne : f 4 false ≠ f 4 true)
    {a b : Fin 5 → Bool} (cmp : Ordered a b) :
    Ordered (fun i => f i (a i)) (fun i => f i (b i)) := by
  rcases cmp with le | ge <;> cases h : f 4 false
  · exact Or.inl fun i => (sameDirection _ _ (ord i) ne _ _ (le i)).1 h
  · exact Or.inr fun i => (sameDirection _ _ (ord i) ne _ _ (le i)).2 h
  · exact Or.inr fun i => (sameDirection _ _ (ord i) ne _ _ (ge i)).1 h
  · exact Or.inl fun i => (sameDirection _ _ (ord i) ne _ _ (ge i)).2 h

/-- If a column is incomparable with the implicit one, the output is
insensitive to the binding at the implicit row. Every such column then
has the same value as a fixed response to the flipped binding bit. -/
theorem flipped (nd : (one w F E).free.Nodup)
    (inj : Set.InjOn label ((one w F E).free.toFinset : Set Nat))
    (all : (one w F E).free.toFinset.image label = Finset.univ)
    (j : Fin 4) (ne : j ≠ 3) (bad : ¬chain (programTable (one w F E) label) j) :
    ∀ i, programTable (one w F E) label i j =
      H w E label i (!(F.eval (input label 3 4))) := by
  obtain ⟨p,hp,vary⟩ := columnMove inj j ne all
  by_cases part : p ∈ occurrences F
  case neg => exact (bad (unate E p (tailSingle nd hp part).le (tailChanges part vary))).elim
  have dich := rowDichotomy nd inj all
  have value (i) : programTable (one w F E) label i j =
      H w E label i (F.eval (input label j i)) :=
    (firstOnly nd part (x := input label 3 i) (y := input label j i)
      (fun q h => (vary i q h).2) (rfl : F.eval (input label j i) = _)).symm
  have flat : H w E label 4 false = H w E label 4 true := by
    by_contra diff
    have ord (i) : Ordered (H w E label 4) (H w E label i) := by
      rcases dich i with eq | h
      · rw [eq]; exact Or.inl fun _ => le_rfl
      · exact h.1
    have count := Multiset.count_eq_one_of_mem (Multiset.nodup_add.mp nd).1 part
    have cmp := unate F p count.le (x := input label 3) (y := input label j)
      (fun i q h => vary i q (Multiset.mem_add.mpr (Or.inl h)))
    apply bad
    unfold chain
    rw [funext value]
    exact orderedResponse _ ord diff cmp
  have shift (i : Fin 5) (k : Fin 4) :
      H w E label i (F.eval (input label k i)) =
      H w E label i (F.eval (input label k 4)) := by
    rcases dich i with eq | h
    · rw [←eq]
      cases F.eval (input label k i) <;> cases F.eval (input label k 4) <;>
        first | rfl | exact flat | exact flat.symm
    · rw [h.2 k]
  have flip : F.eval (input label j 4) = !(F.eval (input label 3 4)) := by
    by_cases eq : F.eval (input label j 4) = F.eval (input label 3 4)
    · exfalso
      apply bad
      left
      intro i
      dsimp only
      rw [value i,shift i j,eq,←shift i 3]
      exact le_rfl
    · revert eq
      cases F.eval (input label j 4) <;> cases F.eval (input label 3 4) <;> decide
  intro i
  rw [value i,shift i j,flip]

theorem structuralOne (nd : (one w F E).free.Nodup)
    (inj : Set.InjOn label ((one w F E).free.toFinset : Set Nat))
    (all : (one w F E).free.toFinset.image label = Finset.univ)
    (diff : distinctTable (programTable (one w F E) label)) :
    structural (programTable (one w F E) label) := by
  apply twoChains
  intro a b a3 b3 na nb
  by_contra ne
  obtain ⟨i,h⟩ := diff.2 a b ne
  exact h ((flipped nd inj all a a3 na i).trans (flipped nd inj all b b3 nb i).symm)

end OneWire

theorem lowSharing (P : Program) (label : Nat → Fin 7) (live : P.realBindings)
    (nd : P.free.Nodup) (share : P.sharing ≤ 1)
    (inj : Set.InjOn label (P.free.toFinset : Set Nat))
    (all : P.free.toFinset.image label = Finset.univ)
    (diff : distinctTable (programTable P label)) :
    PEqualNP.Represents.RepSizeAtMost (programTable P label) 13 := by
  have count := (LinearProgram.bindingsBound P live).trans share
  suffices h : structural (programTable P label) from bound _ diff h.1 h.2
  cases P with
  | output E =>
    apply twoChains
    intro a _ ne _ bad _
    obtain ⟨p,hp,vary⟩ := columnMove inj a ne all
    exact (bad (unate E p (Multiset.count_eq_one_of_mem nd hp).le vary)).elim
  | bind w F body =>
    cases body with
    | output E => exact OneWire.structuralOne nd inj all diff
    | bind v G tail => simp [Program.names] at count

#print axioms lowSharing
end ColumnPolarity
