import ResidualCore

namespace PackedProgram

open TightExpressions LinkedExpressions

def raw (i : Fin 9) : BitVec 80 :=
  if h : i.val < 7 then
    let x := (ReadOnceTables.raw ⟨i.val,h⟩).toNat
    BitVec.ofNat 80 (x ||| (x <<< 20) ||| (x <<< 40) ||| (x <<< 60))
  else if i.val = 7 then BitVec.ofNat 80 ((1048575 <<< 40) ||| (1048575 <<< 60))
  else BitVec.ofNat 80 ((1048575 <<< 20) ||| (1048575 <<< 60))

def column (a b : Bool) (k : Fin 20) : Fin 80 :=
  ⟨(if a then 40 else 0) + (if b then 20 else 0) + k.val,by cases a <;> cases b <;> simp <;> omega⟩

theorem rawReal (i : Fin 7) (a b : Bool) (k : Fin 20) :
    (raw (i.castAdd 2)).getLsbD (column a b k).val = (ReadOnceTables.raw i).getLsbD k.val := by
  revert i a b k
  decide +kernel

theorem rawFirst (a b : Bool) (k : Fin 20) :
    (raw 7).getLsbD (column a b k).val = a := by
  revert a b k
  decide +kernel

theorem rawSecond (a b : Bool) (k : Fin 20) :
    (raw 8).getLsbD (column a b k).val = b := by
  revert a b k
  decide +kernel

def named (label : Nat → Fin 7) (first second : Option Nat) (p : Nat) : Fin 9 :=
  if second = some p then 8 else if first = some p then 7 else (label p).castAdd 2

def packed (E : Expression) (label : Nat → Fin 7) (first second : Option Nat) : BitVec 80 :=
  E.wordEval (fun p => raw (named label first second p))

theorem atBit (E : Expression) (label : Nat → Fin 7) (first second : Option Nat)
    (a b : Bool) (k : Fin 20) :
    (packed E label first second).getLsbD (column a b k).val =
      E.eval (fun p => if second = some p then b else if first = some p then a else
        (ReadOnceTables.raw (label p)).getLsbD k.val) := by
  unfold packed
  rw [TightExpressions.wordBit E _ (column a b k)]
  apply TightExpressions.evalCongr
  intro p _
  by_cases q : second = some p
  · simpa only [named,q,↓reduceIte] using rawSecond a b k
  · by_cases s : first = some p
    · simpa only [named,q,s,↓reduceIte] using rawFirst a b k
    · simpa only [named,q,s,↓reduceIte] using rawReal (label p) a b k

def useOne (part body : BitVec 80) : Nat :=
  let mask := 1048575
  let z := part.toNat &&& mask
  (z &&& (body.toNat >>> 40)) ||| ((mask ^^^ z) &&& body.toNat)

def useTwo (part subpart body : BitVec 80) : Nat :=
  let mask := 1048575
  let x := part.toNat &&& mask
  let y := useOne part subpart
  let x0 := mask ^^^ x
  let y0 := mask ^^^ y
  ((x0 &&& y0) &&& body.toNat) |||
  ((x0 &&& y) &&& (body.toNat >>> 20)) |||
  ((x &&& y0) &&& (body.toNat >>> 40)) |||
  ((x &&& y) &&& (body.toNat >>> 60))

theorem useOneBit (part body : BitVec 80) (k : Fin 20) :
    (useOne part body).testBit k.val = body.getLsbD (column (part.getLsbD k.val) false k).val := by
  have mask : ∀ i : Fin 20, (1048575 : Nat).testBit i.val = true := by decide +kernel
  unfold useOne
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,mask,BitVec.getLsbD]
  by_cases bit : part.toNat.testBit k.val = true
  · simp [bit,column]
  · have off : part.toNat.testBit k.val = false := Bool.eq_false_iff.mpr bit
    simp [off,column]

theorem useTwoBit (part subpart body : BitVec 80) (k : Fin 20) :
    (useTwo part subpart body).testBit k.val =
      body.getLsbD (column (part.getLsbD k.val) ((useOne part subpart).testBit k.val) k).val := by
  have mask : ∀ i : Fin 20, (1048575 : Nat).testBit i.val = true := by decide +kernel
  unfold useTwo
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,mask,BitVec.getLsbD]
  by_cases a : part.toNat.testBit k.val = true <;>
    by_cases b : (useOne part subpart).testBit k.val = true
  · simp [a,b,column]
  · have off : (useOne part subpart).testBit k.val = false := Bool.eq_false_iff.mpr b
    simp [a,off,column]
  · have off : part.toNat.testBit k.val = false := Bool.eq_false_iff.mpr a
    simp [off,b,column]
  · have offA : part.toNat.testBit k.val = false := Bool.eq_false_iff.mpr a
    have offB : (useOne part subpart).testBit k.val = false := Bool.eq_false_iff.mpr b
    simp [offA,offB,column]

theorem one (p : Nat) (F E : Expression) (label : Nat → Fin 7) (k : Fin 20) :
    (useOne (packed F label none none) (packed E label (some p) none)).testBit k.val =
      (Program.bind p F (.output E)).eval
        (fun i => (ReadOnceTables.raw (label i)).getLsbD k.val) := by
  rw [useOneBit,atBit]
  have first := atBit F label none none false false k
  rw [show (column false false k).val = k.val by simp [column]] at first
  rw [first]
  simp only [reduceCtorEq,↓reduceIte,Program.eval]
  apply TightExpressions.evalCongr
  intro i hi
  by_cases same : i = p
  · subst i
    simp
  · have other : p ≠ i := Ne.symm same
    simp [other,Function.update_of_ne same]

theorem two (p q : Nat) (F G E : Expression) (label : Nat → Fin 7) (k : Fin 20) :
    (useTwo (packed F label none none) (packed G label (some p) none)
      (packed E label (some p) (some q))).testBit k.val =
      (Program.bind p F (.bind q G (.output E))).eval
        (fun i => (ReadOnceTables.raw (label i)).getLsbD k.val) := by
  rw [useTwoBit,atBit]
  have first := atBit F label none none false false k
  rw [show (column false false k).val = k.val by simp [column]] at first
  rw [first,one]
  simp only [reduceCtorEq,↓reduceIte,Program.eval]
  apply TightExpressions.evalCongr
  intro i hi
  by_cases sameQ : i = q
  · subst i
    simp
  · have otherQ : q ≠ i := Ne.symm sameQ
    rw [Function.update_of_ne sameQ]
    by_cases sameP : i = p
    · subst i
      simp [otherQ]
    · have otherP : p ≠ i := Ne.symm sameP
      simp [otherP,otherQ,Function.update_of_ne sameP]

#print axioms one
#print axioms two

end PackedProgram

namespace ProgramScopes

open LinkedExpressions TightExpressions

def inputs (E : Expression) (u v : Option Nat) : Multiset Nat :=
  (occurrences E).filter fun i => u ≠ some i ∧ v ≠ some i

theorem plainInputs (E : Expression) : inputs E none none = occurrences E := by
  apply Multiset.filter_eq_self.mpr
  intro i _
  simp

theorem firstInputs (w : Nat) (E : Expression) : inputs E (some w) none = (occurrences E).filter (· ≠ w) := by
  apply Multiset.filter_congr
  intro i _
  simp [eq_comm]

theorem bothInputs (u v : Nat) (E : Expression) :
    inputs E (some u) (some v) = ((occurrences E).filter (· ≠ v)).filter (· ≠ u) := by
  unfold inputs
  rw [Multiset.filter_filter]
  apply Multiset.filter_congr
  intro i _
  simp [eq_comm]

theorem oneFree (w : Nat) (F E : Expression) :
    (Program.bind w F (.output E)).free = occurrences F + inputs E (some w) none := by
  rw [firstInputs]
  rfl

theorem twoFree (u v : Nat) (F G E : Expression) :
    (Program.bind u F (.bind v G (.output E))).free =
      occurrences F + inputs G (some u) none + inputs E (some u) (some v) := by
  rw [firstInputs,bothInputs]
  simp only [Program.free,Multiset.filter_add]
  ac_rfl

end ProgramScopes

namespace OccurrenceDescriptors

open LinkedExpressions TightExpressions

def usage (E : Expression) (label : Nat → Fin 7) (u v : Option Nat) : Multiset (Fin 9) :=
  (occurrences E).map (PackedProgram.named label u v)

theorem leftTag (label : Nat → Fin 7) (u v : Option Nat) (i : Nat) :
    (7 : Fin 9) = PackedProgram.named label u v i ↔ u = some i ∧ v ≠ some i := by
  by_cases q : v = some i
  · simp [PackedProgram.named,q]
  · by_cases p : u = some i
    · simp [PackedProgram.named,p,q]
    · have low := (label i).isLt
      have diff : (7 : Fin 9) ≠ (label i).castAdd 2 := by
        intro same
        have vals := congrArg Fin.val same
        change 7 = (label i).val at vals
        omega
      simp [PackedProgram.named,p,q,diff]

theorem rightTag (label : Nat → Fin 7) (u v : Option Nat) (i : Nat) :
    (8 : Fin 9) = PackedProgram.named label u v i ↔ v = some i := by
  by_cases q : v = some i
  · simp [PackedProgram.named,q]
  · by_cases p : u = some i
    · simp [PackedProgram.named,p,q]
    · have low := (label i).isLt
      have diff : (8 : Fin 9) ≠ (label i).castAdd 2 := by
        intro same
        have vals := congrArg Fin.val same
        change 8 = (label i).val at vals
        omega
      simp [PackedProgram.named,p,q,diff]

theorem leftCount (E : Expression) (label : Nat → Fin 7) (u v : Option Nat) :
    (usage E label u v).count 7 = ((occurrences E).filter fun i => u = some i ∧ v ≠ some i).card := by
  rw [usage,Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro i _
  exact leftTag label u v i

theorem rightCount (E : Expression) (label : Nat → Fin 7) (u v : Option Nat) :
    (usage E label u v).count 8 = ((occurrences E).filter fun i => v = some i).card := by
  rw [usage,Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro i _
  exact rightTag label u v i

theorem rawUsage (E : Expression) (label : Nat → Fin 7) (u v : Option Nat) :
    (usage E label u v).filter (fun i => i.val < 7) =
      (ProgramScopes.inputs E u v).map (fun i => (label i).castAdd 2) := by
  rw [usage,Multiset.filter_map]
  have allowed (i : Nat) : (PackedProgram.named label u v i).val < 7 ↔ u ≠ some i ∧ v ≠ some i := by
    by_cases q : v = some i
    · simp [PackedProgram.named,q]
    · by_cases p : u = some i
      · simp [PackedProgram.named,p,q]
      · simp [PackedProgram.named,p,q,(label i).isLt]
  have filterEq : (occurrences E).filter ((fun i : Fin 9 => i.val < 7) ∘ PackedProgram.named label u v) =
      ProgramScopes.inputs E u v := by
    apply Multiset.filter_congr
    intro i _
    exact allowed i
  rw [filterEq]
  apply Multiset.map_congr rfl
  intro i hi
  have inside := (Multiset.mem_filter.mp hi).2
  simp [PackedProgram.named,inside.1,inside.2]

#print axioms leftCount
#print axioms rightCount
#print axioms rawUsage

end OccurrenceDescriptors
