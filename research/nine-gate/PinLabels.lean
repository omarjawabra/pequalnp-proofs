import SquareLift

/-! Recover the explicit row and column pins from a small support and
a subtable with distinct rows and columns. -/
namespace PinLabels
open LinkedExpressions ReadOnceTables ResidualProgramTables SquareLift PEqualNP.Represents

def observe (S : Finset Nat) (p : Nat) : Option S :=
  if h : p ∈ S then some ⟨p,h⟩ else none

theorem seen {S : Finset Nat} {p x y : Nat} (hp : p ∈ S)
    (eq : observe S x = observe S y) : p = x ↔ p = y := by
  unfold observe at eq
  split_ifs at eq <;> simp_all
  constructor <;> intro e <;> subst p <;> contradiction

def place {S : Finset Nat} {k : Nat} (e : S ≃ Fin k) (p : Nat) : Fin (k+1) :=
  if h : p ∈ S then (e ⟨p,h⟩).castSucc else Fin.last k

theorem matchPin {S : Finset Nat} {k : Nat} (e : S ≃ Fin k) {p : Nat} (hp : p ∈ S) (x : Nat) :
    (e ⟨p,hp⟩).val = (place e x).val ↔ p = x := by
  unfold place
  split
  · simp [← Fin.ext_iff]
  · rename_i hn
    have ne : p ≠ x := fun h => hn (h ▸ hp)
    simp [ne,Nat.ne_of_lt (e ⟨p,hp⟩).isLt]

def label {R N : Finset Nat} (r : R ≃ Fin 4) (c : N ≃ Fin 3) (p : Nat) : Fin 7 :=
  if h : p ∈ R then ⟨(r ⟨p,h⟩).val,by omega⟩
  else if h : p ∈ N then ⟨4+(c ⟨p,h⟩).val,by omega⟩ else 0

theorem injective {S R N : Finset Nat} (r : R ≃ Fin 4) (c : N ≃ Fin 3)
    (cover : ∀ p ∈ S, p ∈ R ∨ p ∈ N) : Set.InjOn (label r c) (S : Set Nat) := by
  intro p hp q hq eq
  have a := cover p hp
  have b := cover q hq
  have val := congrArg Fin.val eq
  unfold label at val
  split_ifs at val <;> simp only at val
  all_goals first | omega | tauto | simpa [← Fin.ext_iff] using val

theorem entries {P : Program} {A : Square} {row col : Fin 5 → Nat}
    (value : ∀ i j, A i j = P.eval (fun p => decide (p = row i ∨ p = col j)))
    {R N : Finset Nat} (r : R ≃ Fin 4) (c : N ≃ Fin 3)
    (cover : ∀ p ∈ P.free, p ∈ R ∨ p ∈ N)
    (left : ∀ p ∈ R, ∀ j, p ≠ col j) (right : ∀ p ∈ N, ∀ i, p ≠ row i) (i j : Fin 5) :
    programTable P (label r c) (place r (row i)) (place c (col j)) = A i j := by
  rw [value]
  apply ColumnPolarity.progAgrees
  intro p hp
  rw [ColumnPolarity.bits]
  by_cases h : p ∈ R
  · simp [label,h,left p h j,matchPin r h (row i)]
  · have a := (cover p hp).resolve_left h
    simp [label,h,a,right p a i,matchPin c a (col j)]

theorem distinctFactor (A : Square) (B : Fin 5 → Fin 4 → Bool)
    (f : Fin 5 → Fin 5) (g : Fin 5 → Fin 4) (factor : ∀ i j, B (f i) (g j) = A i j)
    (u : Fin 5 → Fin 5) (v : Fin 4 → Fin 5) (diff : distinctTable (fun i j => A (u i) (v j))) :
    Function.Surjective f ∧ Function.Surjective g ∧ distinctTable B := by
  have rows : Function.Bijective (f ∘ u) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,rfl⟩
    intro i j eq
    by_contra ne
    obtain ⟨k,h⟩ := diff.1 i j ne
    exact h (by dsimp only; rw [←factor,←factor,show f (u i) = f (u j) from eq])
  have cols : Function.Bijective (g ∘ v) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,rfl⟩
    intro i j eq
    by_contra ne
    obtain ⟨k,h⟩ := diff.2 i j ne
    exact h (by dsimp only; rw [←factor,←factor,show g (v i) = g (v j) from eq])
  refine ⟨fun i => ?_,fun j => ?_,?_,?_⟩
  · obtain ⟨a,h⟩ := rows.2 i
    exact ⟨u a,h⟩
  · obtain ⟨a,h⟩ := cols.2 j
    exact ⟨v a,h⟩
  · intro i j ne
    obtain ⟨a,rfl⟩ := rows.2 i
    obtain ⟨b,rfl⟩ := rows.2 j
    obtain ⟨k,h⟩ := diff.1 a b (fun eq => ne (congrArg _ eq))
    exact ⟨g (v k),by simpa only [Function.comp_apply,factor] using h⟩
  · intro i j ne
    obtain ⟨a,rfl⟩ := cols.2 i
    obtain ⟨b,rfl⟩ := cols.2 j
    obtain ⟨k,h⟩ := diff.2 a b (fun eq => ne (congrArg _ eq))
    exact ⟨f (u k),by simpa only [Function.comp_apply,factor] using h⟩

/-- A distinct five-by-four subtable forces at least four explicit row
pins and three explicit column pins. Seven pins therefore suffice for an
exact labeling with only the implicit row and column left over. -/
theorem compress (P : Program) (A : Square) (row col : Fin 5 → Nat)
    (apart : ∀ i j, row i ≠ col j)
    (value : ∀ i j, A i j = P.eval (fun p => decide (p = row i ∨ p = col j)))
    (small : P.free.toFinset.card ≤ 7)
    (u : Fin 5 → Fin 5) (v : Fin 4 → Fin 5) (diff : distinctTable (fun i j => A (u i) (v j))) :
    ∃ (l : Nat → Fin 7) (f : Fin 5 → Fin 5) (g : Fin 5 → Fin 4),
      P.free.toFinset.card = 7 ∧ Set.InjOn l (P.free.toFinset : Set Nat) ∧
      P.free.toFinset.image l = Finset.univ ∧
      Function.Surjective f ∧ Function.Surjective g ∧
      distinctTable (programTable P l) ∧ (∀ i j, programTable P l (f i) (g j) = A i j) := by
  classical
  let S := P.free.toFinset
  let isRow := fun p => ∃ i, p = row i
  let R := S.filter isRow
  let N := S.filter (fun p => ¬ isRow p)
  have total : R.card + N.card = P.free.toFinset.card := Finset.card_filter_add_card_filter_not isRow
  have cover (p) (hp : p ∈ S) : p ∈ R ∨ p ∈ N := by
    by_cases h : isRow p
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp,h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hp,h⟩)
  have left (p) (hp : p ∈ R) (j) : p ≠ col j := by
    obtain ⟨i,rfl⟩ := (Finset.mem_filter.mp hp).2
    exact apart i j
  have right (p) (hp : p ∈ N) (i) : p ≠ row i :=
    fun h => (Finset.mem_filter.mp hp).2 ⟨i,h⟩
  have rowInj : Function.Injective (fun i => observe R (row (u i))) := by
    intro a b eq
    by_contra ne
    obtain ⟨k,h⟩ := diff.1 a b ne
    apply h
    dsimp only
    rw [value,value]
    apply ColumnPolarity.progAgrees
    intro p hp
    rcases cover p (Multiset.mem_toFinset.mpr hp) with hr | hn
    · simp [seen hr eq]
    · simp [right p hn]
  have colInj : Function.Injective (fun i => observe N (col (v i))) := by
    intro a b eq
    by_contra ne
    obtain ⟨k,h⟩ := diff.2 a b ne
    apply h
    dsimp only
    rw [value,value]
    apply ColumnPolarity.progAgrees
    intro p hp
    rcases cover p (Multiset.mem_toFinset.mpr hp) with hr | hn
    · simp [left p hr]
    · simp [seen hn eq]
  have rows := Fintype.card_le_of_injective _ rowInj
  have cols := Fintype.card_le_of_injective _ colInj
  simp only [Fintype.card_option,Fintype.card_coe,Fintype.card_fin] at rows cols
  have seven : P.free.toFinset.card = 7 := by omega
  let r : R ≃ Fin 4 := Finset.equivFinOfCardEq (by omega)
  let c : N ≃ Fin 3 := Finset.equivFinOfCardEq (by omega)
  have inj := injective r c cover
  have all : P.free.toFinset.image (label r c) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn inj,seven,Fintype.card_fin]
  have factor := entries value r c (fun p hp => cover p (Multiset.mem_toFinset.mpr hp)) left right
  obtain ⟨hf,hg,distinct⟩ := distinctFactor A (programTable P (label r c))
    (place r ∘ row) (place c ∘ col) factor u v diff
  exact ⟨label r c,place r ∘ row,place c ∘ col,seven,inj,all,hf,hg,distinct,factor⟩

#print axioms compress
end PinLabels
