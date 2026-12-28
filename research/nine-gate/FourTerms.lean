import FourCatalog
import SquareLift

namespace FourMasks
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open SquareLift ColumnCases

abbrev Table := Fin 4 → Fin 4 → Bool

def gate (op : Op) : Gate := ⟨.or,[4+op.1,4+op.2]⟩

def values (i j : Fin 4) (xs : List Nat) :=
  List.ofFn (fun r : Fin 4 => decide (r = i)) ++ xs.map (fun x => x.testBit j.val)

theorem start : ∀ i j : Fin 4, values i j [1,2,4,8] = oneEach i j := by decide

theorem read (i j : Fin 4) (xs : List Nat) (k : Nat) :
    (values i j xs).getD (4+k) false = (xs.getD k 0).testBit j.val := by
  unfold values
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp),
    List.length_ofFn,Nat.add_sub_cancel_left,List.getElem?_map,List.getD_eq_getElem?_getD]
  cases xs[k]? <;> simp

theorem run (i j : Fin 4) (ops : List Op) (xs : List Nat) :
    (ops.map gate).foldl step (values i j xs) = values i j (ops.foldl merge xs) := by
  induction ops generalizing xs with
  | nil => rfl
  | cons op ops ih =>
    have next : step (values i j xs) (gate op) = values i j (merge xs op) := by
      simp only [step,gate,List.map_cons,List.map_nil,read]
      simp [GateOp.eval,values,merge,Nat.testBit_or]
    simp only [List.map_cons,List.foldl_cons,next,ih]

theorem len (ops : List Op) : (masks ops).length = 4+ops.length := by
  suffices ∀ xs : List Nat, (ops.foldl merge xs).length = xs.length + ops.length from
    this [1,2,4,8]
  induction ops with
  | nil => simp
  | cons op ops ih =>
    intro xs
    rw [List.foldl_cons,ih]
    simp [merge]; omega

def ok (g : Gate) := g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def bit (A : Table) (r i j : Fin 4) := decide (r = i) && A r j

theorem rowRead (i j : Fin 4) (xs : List Nat) (tail : List Bool) (r : Fin 4) :
    (values i j xs ++ tail).getD r.val false = decide (r = i) := by
  unfold values
  rw [List.append_assoc,List.getD_append _ _ _ _ (by simp),
    List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

theorem makeTerm (A : Table) (xs : List Nat) (r : Fin 4)
    (avail : code (A r) = 0 ∨ code (A r) = 15 ∨ code (A r) ∈ xs) :
    ∃ g : Gate, ok g ∧ ∀ (i j : Fin 4) (tail : List Bool),
      step (values i j xs ++ tail) g = values i j xs ++ (tail ++ [bit A r i j]) := by
  have eq (j) := (codeBit (A r) j).symm
  rcases avail with empty | full | mem
  · refine ⟨⟨.and,[0,1]⟩,by simp [ok],?_⟩
    intro i j tail
    have a := rowRead i j xs tail 0
    have b := rowRead i j xs tail 1
    change _ = decide ((0 : Fin 4) = i) at a
    simp only [step,List.map_cons,List.map_nil,show (0 : Nat) = (0 : Fin 4).val from rfl,
      show (1 : Nat) = (1 : Fin 4).val from rfl,a,b,bit,eq j,empty,List.append_assoc]
    fin_cases i <;> simp [GateOp.eval]
  · refine ⟨⟨.and,[r.val]⟩,by simp [ok],?_⟩
    intro i j tail
    have on : (15 : Nat).testBit j.val = true := by fin_cases j <;> decide
    simp only [step,List.map_cons,List.map_nil,rowRead]
    simp [GateOp.eval,bit,eq j,full,on]
  · obtain ⟨k,hk⟩ := List.get_of_mem mem
    refine ⟨⟨.and,[r.val,4+k.val]⟩,by simp [ok],?_⟩
    intro i j tail
    have below : 4+k.val < (values i j xs).length := by simp [values]; omega
    have select : (values i j xs ++ tail).getD (4+k.val) false = A r j := by
      rw [List.getD_append _ _ _ _ below,read,List.getD_eq_getElem _ _ k.isLt]
      exact (congrArg (fun n => Nat.testBit n j.val) hk).trans (codeBit (A r) j)
    simp only [step,List.map_cons,List.map_nil,rowRead,select]
    simp [GateOp.eval,bit]

def joins : List Gate := [⟨.or,[13,14]⟩,⟨.or,[15,16]⟩,⟨.or,[17,18]⟩]

theorem joined (xs : List Bool) (size : xs.length = 13) (a b c d : Bool) :
    (joins.foldl step (xs ++ [a,b,c,d])).getD 19 false = ((a || b) || (c || d)) := by
  simp only [joins,List.foldl_cons,List.foldl_nil,step,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append,List.getD_eq_getElem?_getD]
  simp [size,GateOp.eval,Bool.or_assoc]

theorem build (A : Table) (ops : List Op) (size : ops.length = 5)
    (avail : ∀ r, code (A r) = 0 ∨ code (A r) = 15 ∨ code (A r) ∈ masks ops) :
    RepSizeAtMost A 12 := by
  obtain ⟨a,ha,ea⟩ := makeTerm A _ 0 (avail 0)
  obtain ⟨b,hb,eb⟩ := makeTerm A _ 1 (avail 1)
  obtain ⟨c,hc,ec⟩ := makeTerm A _ 2 (avail 2)
  obtain ⟨d,hd,ed⟩ := makeTerm A _ 3 (avail 3)
  refine ⟨⟨ops.map gate ++ [a,b,c,d] ++ joins,19⟩,?_,by simp [Circuit.size,size,joins],?_⟩
  · intro g hg
    simp only [List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with (⟨op,_,rfl⟩ | rfl | rfl | rfl | rfl) | rest
    · simp [gate]
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · simp [joins] at rest
      rcases rest with rfl | rfl | rfl <;> simp
  · intro i j
    change ((ops.map gate ++ [a,b,c,d] ++ joins).foldl step (oneEach i j)).getD 19 false = _
    rw [List.foldl_append,List.foldl_append,←start,run]
    change (joins.foldl step ([a,b,c,d].foldl step (values i j (masks ops)))).getD 19 false = _
    rw [←List.append_nil (values i j (masks ops))]
    simp only [List.foldl_cons,List.foldl_nil,ea,eb,ec,ed]
    simp only [List.nil_append,List.cons_append]
    rw [joined _ (by simp [values,len,size])]
    fin_cases i <;> simp [bit]

end FourMasks
