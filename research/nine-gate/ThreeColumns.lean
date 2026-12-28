import SquareLift

/-! Three column profiles suffice for a direct construction. Share all
three pairwise ORs, select one term per row, then OR the five terms. -/
namespace ThreeColumns
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents SquareLift

abbrev Table := Fin 5 → Fin 3 → Bool

def pairs : List Gate := [⟨.or,[5,6]⟩,⟨.or,[5,7]⟩,⟨.or,[6,7]⟩]

def pick (r : Fin 5) : Bool → Bool → Bool → Gate
  | false,false,false => ⟨.and,[0,1]⟩
  | true,false,false => ⟨.and,[r.val,5]⟩
  | false,true,false => ⟨.and,[r.val,6]⟩
  | false,false,true => ⟨.and,[r.val,7]⟩
  | true,true,false => ⟨.and,[r.val,8]⟩
  | true,false,true => ⟨.and,[r.val,9]⟩
  | false,true,true => ⟨.and,[r.val,10]⟩
  | true,true,true => ⟨.and,[r.val]⟩

def term (A : Table) (r : Fin 5) := pick r (A r 0) (A r 1) (A r 2)

def combine : List Gate :=
  [⟨.or,[11,12]⟩,⟨.or,[13,14]⟩,⟨.or,[16,17]⟩,⟨.or,[18,15]⟩]

def circuit (A : Table) : Circuit :=
  ⟨pairs ++ [term A 0,term A 1,term A 2,term A 3,term A 4] ++ combine,19⟩

def base (i : Fin 5) (j : Fin 3) := pairs.foldl step (oneEach i j)

def bit (A : Table) (i : Fin 5) (j : Fin 3) (r : Fin 5) :=
  decide (r = i) && A r j

theorem pickValue : ∀ (i r : Fin 5) (j : Fin 3) (a b c : Bool),
    (pick r a b c).op.eval ((pick r a b c).inputs.map (fun p => (base i j).getD p false)) =
      (decide (r = i) && (if j = 0 then a else if j = 1 then b else c)) := by
  decide +kernel

theorem appendTerm (A : Table) (i : Fin 5) (j : Fin 3) (r : Fin 5) (l : List Bool) :
    step (base i j ++ l) (term A r) = base i j ++ (l ++ [bit A i j r]) := by
  have small : ∀ p ∈ (term A r).inputs, p < (base i j).length := by
    have check : ∀ (i r : Fin 5) (j : Fin 3) (a b c : Bool),
        ∀ p ∈ (pick r a b c).inputs, p < (base i j).length := by decide +kernel
    exact check i r j _ _ _
  have read : (term A r).inputs.map (fun p => (base i j ++ l).getD p false) =
      (term A r).inputs.map (fun p => (base i j).getD p false) :=
    List.map_congr_left fun p hp => List.getD_append _ _ _ _ (small p hp)
  unfold step
  rw [read,List.append_assoc,term,pickValue,bit]
  fin_cases j <;> rfl

theorem finish : ∀ (i : Fin 5) (j : Fin 3) (a b c d e : Bool),
    (combine.foldl step (base i j ++ [a,b,c,d,e])).getD 19 false =
      (((a || b) || (c || d)) || e) := by decide +kernel

theorem upper (A : Table) : RepSizeAtMost A 12 := by
  refine ⟨circuit A,?_,by simp [Circuit.size,circuit,pairs,combine],?_⟩
  · intro g hg
    have ok (r : Fin 5) : (term A r).op = .and ∧ (term A r).inputs.length ≤ 2 := by
      unfold term
      cases A r 0 <;> cases A r 1 <;> cases A r 2 <;> simp [pick]
    simp [circuit,pairs,combine] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [(ok _).1,(ok _).2]
  · intro i j
    change ((pairs ++ [term A 0,term A 1,term A 2,term A 3,term A 4] ++ combine).foldl
      step (oneEach i j)).getD 19 false = A i j
    rw [List.foldl_append,List.foldl_append]
    change (combine.foldl step ([term A 0,term A 1,term A 2,term A 3,term A 4].foldl step
      (base i j))).getD 19 false = A i j
    rw [←List.append_nil (base i j)]
    simp only [List.foldl_cons,List.foldl_nil,appendTerm]
    simp only [List.nil_append,List.cons_append]
    rw [finish]
    fin_cases i <;> simp [bit]

theorem lift (A : Table) (g : Fin 5 → Fin 3) (onto : Function.Surjective g) :
    RepSizeAtMost (fun i j => A i (g j)) 14 :=
  (PEqualNP.Outside.L_meta_25464 5 5 5 3 12 0 A id g Function.surjective_id onto).1 (upper A)

def columns (A : Square) := Finset.univ.image (fun j i => A i j)

/-- Keep one representative of every profile, then add indices until
exactly three representatives remain. This also handles constant tables. -/
theorem few (A : Square) (small : (columns A).card ≤ 3) : RepSizeAtMost A 14 := by
  classical
  let col := fun j i => A i j
  let pickIndex := Function.invFun col
  let S := (columns A).image pickIndex
  have limit : S.card ≤ 3 := Finset.card_image_le.trans small
  obtain ⟨T,sub,_,size⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ S) limit (by simp)
  let e : T ≃ Fin 3 := Finset.equivFinOfCardEq size
  have hit (j) : pickIndex (col j) ∈ T := sub (Finset.mem_image.mpr
    ⟨col j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩)
  let g (j : Fin 5) := if h : j ∈ T then e ⟨j,h⟩ else e ⟨pickIndex (col j),hit j⟩
  have onto : Function.Surjective g := by
    intro k
    exact ⟨(e.symm k).val,by simp [g,(e.symm k).property]⟩
  let B : Table := fun i k => A i (e.symm k).val
  have factor : (fun i j => B i (g j)) = A := by
    funext i j
    by_cases h : j ∈ T
    · simp [B,g,h]
    · simp only [B,g,dite_eq_right h,e.symm_apply_apply]
      exact congrFun (Function.invFun_eq (f := col) (b := col j) ⟨j,rfl⟩) i
  exact factor ▸ lift B g onto

theorem eitherSide (A : Square)
    (small : (columns A).card ≤ 3 ∨ (columns (fun i j => A j i)).card ≤ 3) :
    RepSizeAtMost A 14 := by
  rcases small with h | h
  · exact few A h
  · exact transpose (few _ h)

#print axioms lift
#print axioms eitherSide
end ThreeColumns
