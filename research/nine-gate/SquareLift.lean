import ProgramCoverage

/-! Duplicate one column on a 5 by 4 one-hot program, in either orientation. -/
namespace SquareLift

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open ResidualProgramTables LinkedExpressions ColumnPolarity

abbrev Square := Fin 5 → Fin 5 → Bool

def swapInput (k : Nat) : Nat := if k < 5 then k+5 else if k < 10 then k-5 else k

def swapGate (g : Gate) : Gate := ⟨g.op,g.inputs.map swapInput⟩

theorem swapWire (i j : Fin 5) (k : Nat) :
    (oneEach j i).getD (swapInput k) false = (oneEach i j).getD k false := by
  by_cases small : k < 10
  · have check : ∀ i j : Fin 5, ∀ k : Fin 10,
        (oneEach j i).getD (swapInput k.val) false = (oneEach i j).getD k.val false := by
      decide +kernel
    exact check i j ⟨k,small⟩
  · have a : (oneEach j i).length = 10 := by simp [oneEach]
    have b : (oneEach i j).length = 10 := by simp [oneEach]
    rw [show swapInput k = k by simp [swapInput,small,show ¬k < 5 by omega]]
    rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]

def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun t => w.getD t false)]

theorem swapRun (gs : List Gate) (x y : List Bool)
    (size : x.length = y.length) (ten : 10 ≤ x.length)
    (eq : ∀ k, y.getD (swapInput k) false = x.getD k false) :
    ∀ k, ((gs.map swapGate).foldl step y).getD (swapInput k) false =
      (gs.foldl step x).getD k false := by
  induction gs generalizing x y with
  | nil => exact eq
  | cons g gs ih =>
    simp only [List.map_cons,List.foldl_cons]
    apply ih _ _ (by simp [step,size]) (by simp [step]; omega)
    intro k
    have read : (swapGate g).inputs.map (fun t => y.getD t false) =
        g.inputs.map (fun t => x.getD t false) := by
      simp only [swapGate,List.map_map,Function.comp_def,eq]
    unfold step
    rw [read]
    by_cases small : k < x.length
    · have left : swapInput k < y.length := by unfold swapInput; split_ifs <;> omega
      rw [List.getD_append _ _ _ _ left,List.getD_append _ _ _ _ small,eq]
    · have fixed : swapInput k = k := by unfold swapInput; split_ifs <;> omega
      rw [fixed]
      by_cases same : k = x.length
      · subst k
        rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
          List.getElem?_append_right (show y.length ≤ x.length by omega),
          List.getElem?_append_right (le_refl x.length)]
        simp [swapGate,size]
      · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]

theorem transpose {A : Square} {s : Nat} (bound : RepSizeAtMost A s) :
    RepSizeAtMost (fun i j => A j i) s := by
  obtain ⟨C,mono,cap,ok⟩ := bound
  refine ⟨⟨C.gates.map swapGate,swapInput C.output⟩,?_,?_,?_⟩
  · intro g h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    simpa only [swapGate,List.length_map] using mono t ht
  · simpa only [Circuit.size,List.length_map] using cap
  · intro i j
    refine Eq.trans ?_ (ok j i)
    exact swapRun C.gates (oneEach j i) (oneEach i j) (by simp [oneEach])
      (by simp [oneEach]) (swapWire j i) C.output

theorem repeated (P : Program) (label : Nat → Fin 7) (h : ready P label)
    (live : P.realBindings) (sharing : P.sharing ≤ 2)
    (pins : ∀ i ∈ P.free, i < 10) (names : ∀ i ∈ P.names, 10 ≤ i)
    (f : Fin 5 → Fin 5) (g : Fin 5 → Fin 4)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    RepSizeAtMost (fun i j => programTable P label (f i) (g j)) 14 ∧
    RepSizeAtMost (fun i j => programTable P label (f j) (g i)) 14 := by
  obtain ⟨nd,signs,inj,all,diff⟩ := h
  have small := upper P label live nd sharing signs pins names inj all diff
  have wide := (PEqualNP.Outside.L_meta_25464 5 5 5 4 13 0 (programTable P label) f g hf hg).1 small
  exact ⟨wide,transpose wide⟩

#print axioms repeated
end SquareLift
