import FourUpper
import Remaining

/-! Compress each axis to four profiles. A counterexample to the
nine-gate bound must therefore admit a large program. -/
namespace CircuitExtraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open SquareLift ThreeColumns

theorem factorFour (A : Square) (four : (rows A).card = 4) :
    ∃ (f : Fin 5 → Fin 4) (r : Fin 4 → Fin 5), Function.Surjective f ∧
      (∀ i, A (r (f i)) = A i) ∧ Function.Injective (A ∘ r) := by
  classical
  let e : rows A ≃ Fin 4 := Finset.equivFinOfCardEq four
  let profile (i) : rows A := ⟨A i,Finset.mem_image_of_mem A (Finset.mem_univ i)⟩
  let r (j) := Function.invFun A (e.symm j).val
  have hit (j) : A (r j) = (e.symm j).val := by
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp (e.symm j).property
    exact Function.invFun_eq ⟨i,h⟩
  refine ⟨e ∘ profile,r,?_,?_,?_⟩
  · intro j
    refine ⟨r j,?_⟩
    have eq : profile (r j) = e.symm j := Subtype.ext (hit j)
    simp [eq]
  · intro i
    rw [Function.comp_apply,hit,e.symm_apply_apply]
  · intro i j eq
    apply e.symm.injective
    apply Subtype.ext
    rw [←hit,←hit]
    exact eq

theorem fourByFour (A : Square) (r4 : (rows A).card = 4) (c4 : (columns A).card = 4) :
    RepSizeAtMost A 14 := by
  obtain ⟨f,r,hf,hr,inj⟩ := factorFour A r4
  obtain ⟨g,c,hg,hc,_⟩ := factorFour (fun i j => A j i) c4
  let B : FourMasks.Table := fun i j => A (r i) (c j)
  have col (i j) : A i (c (g j)) = A i j := congrFun (hc j) i
  have sep : Function.Injective B := by
    intro i j eq
    apply inj
    funext k
    exact (col _ k).symm.trans ((congrFun eq (g k)).trans (col _ k))
  have factor : (fun i j => B (f i) (g j)) = A := by
    funext i j
    unfold B
    rw [hr,col]
  have bound := (PEqualNP.Outside.L_meta_25464 5 5 4 4 12 0 B f g hf hg).1
    (FourMasks.upper B sep)
  rwa [factor] at bound

/-- The two small-profile constructions eliminate the first disjunct
of the residual reduction. -/
theorem necessary (C : Circuit) (A : Square) (fan : FanInTwo C)
    (size : C.size ≤ 9) (rep : Represents A C) (hard : ¬RepSizeAtMost A 14) :
    9 ≤ (rows A).card + (columns A).card ∧ 8 ≤ (rawPins C).card ∧ largeProgram A := by
  exact (remaining C A fan size rep hard).resolve_left (fun h => hard (fourByFour A h.1 h.2))

/-- No profile condition or extra bound on NOT gates is needed. -/
theorem sevenPins (C : Circuit) (A : Square) (fan : FanInTwo C)
    (size : C.size ≤ 9) (rep : Represents A C) (pins : (rawPins C).card ≤ 7) :
    RepSizeAtMost A 14 := by
  by_contra hard
  have big := (necessary C A fan size rep hard).2.1
  omega

theorem eightProfiles (A : Square) (small : (rows A).card + (columns A).card ≤ 8) :
    RepSizeAtMost A 14 := by
  by_cases few : (columns A).card ≤ 3 ∨ (rows A).card ≤ 3
  · exact eitherSide A few
  · exact fourByFour A (by omega) (by omega)

#print axioms fourByFour
#print axioms necessary
#print axioms sevenPins
#print axioms eightProfiles
end CircuitExtraction
