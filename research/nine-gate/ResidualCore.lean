import PEqualNP.Defs.Represents

/-! The expression and program definitions used in the nine-gate reduction. -/

namespace ReadOnceTables

def table (mask : Nat) (i : Fin 5) (j : Fin 4) : Bool := mask.testBit (4 * i.val + j.val)

def distinctTable (A : Fin 5 → Fin 4 → Bool) : Prop :=
  (∀ i j, i ≠ j → ∃ k, A i k ≠ A j k) ∧ (∀ i j, i ≠ j → ∃ k, A k i ≠ A k j)

-- Four explicit rows and three explicit columns. The last of each is implicit.
def rawWords : Array Nat := #[15, 240, 3840, 61440, 69905, 139810, 279620]

def raw (i : Fin 7) : BitVec 20 := BitVec.ofNat 20 (rawWords[i.val]?.getD 0)

end ReadOnceTables

namespace TightExpressions

inductive Expression where
  | input (wire : Nat)
  | binary (join : Bool) (left right : Expression)
  | inverse (source : Expression)

def Expression.eval (x : Nat → Bool) : Expression → Bool
  | .input i => x i
  | .binary join p q => if join then p.eval x || q.eval x else p.eval x && q.eval x
  | .inverse p => !(p.eval x)

def Expression.vars : Expression → Finset Nat
  | .input i => {i}
  | .binary _ p q => p.vars ∪ q.vars
  | .inverse p => p.vars

def Expression.negations : Expression → Nat
  | .input _ => 0
  | .binary _ p q => p.negations + q.negations
  | .inverse p => p.negations + 1

theorem evalCongr (f : Expression) (x y : Nat → Bool) (agree : ∀ i ∈ f.vars, x i = y i) :
    f.eval x = f.eval y := by
  induction f with
  | input i => exact agree i (by simp [Expression.vars])
  | binary op p q hp hq =>
    have h1 := hp (fun i hi => agree i (Finset.mem_union_left _ hi))
    have h2 := hq (fun i hi => agree i (Finset.mem_union_right _ hi))
    simp [Expression.eval, h1, h2]
  | inverse p ih => simp [Expression.eval, ih agree]

def Expression.wordEval {width : Nat} (raw : Nat → BitVec width) : Expression → BitVec width
  | .input i => raw i
  | .binary join p q => if join then p.wordEval raw ||| q.wordEval raw else p.wordEval raw &&& q.wordEval raw
  | .inverse p => ~~~(p.wordEval raw)

theorem wordBit {width : Nat} (f : Expression) (raw : Nat → BitVec width) (bit : Fin width) :
    (f.wordEval raw).getLsbD bit.val = f.eval (fun wire => (raw wire).getLsbD bit.val) := by
  induction f with
  | input i => rfl
  | binary join p q hp hq =>
    cases join <;> simp [Expression.wordEval, Expression.eval] at hp hq ⊢ <;> rw [hp, hq]
  | inverse p ih => simp [Expression.wordEval, Expression.eval] at ih ⊢; exact ih

end TightExpressions

namespace LinkedExpressions

open TightExpressions

def occurrences : Expression → Multiset Nat
  | .input p => {p}
  | .binary _ p q => occurrences p + occurrences q
  | .inverse p => occurrences p

inductive Program where
  | output (expression : Expression)
  | bind (wire : Nat) (expression : Expression) (body : Program)

def Program.free : Program → Multiset Nat
  | .output E => occurrences E
  | .bind w E body => occurrences E + body.free.filter (· ≠ w)

def Program.names : Program → List Nat
  | .output _ => []
  | .bind w _ body => w :: body.names

def Program.negations : Program → Nat
  | .output E => E.negations
  | .bind _ E body => E.negations + body.negations

def Program.eval (x : Nat → Bool) : Program → Bool
  | .output E => E.eval x
  | .bind w E body => body.eval (Function.update x w (E.eval x))

def Program.sharing : Program → Nat
  | .output _ => 0
  | .bind w _ body => body.sharing + (body.free.count w - 1)

def Program.realBindings : Program → Prop
  | .output _ => True
  | .bind w _ body => 2 ≤ body.free.count w ∧ body.realBindings

theorem filterCountAway (a b : Nat) (different : a ≠ b) (M : Multiset Nat) :
    (M.filter (· ≠ b)).count a = M.count a := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons p tail ih =>
    by_cases same : p = b
    · subst p
      simp [different,ih]
    · simp [same,ih,Multiset.count_cons]

end LinkedExpressions

namespace LinkedExtraction

theorem filter_card (M : Multiset Nat) (o : Nat) :
    (M.filter (· ≠ o)).card + M.count o = M.card := by
  have partition := congrArg Multiset.card (Multiset.filter_add_not (fun i => i ≠ o) M)
  simp only [Multiset.card_add,not_not] at partition
  have order : M.filter (· = o) = M.filter (o = ·) := by
    apply Multiset.filter_congr
    intro i hi
    exact eq_comm
  simpa only [order,Multiset.count_eq_card_filter_eq] using partition

end LinkedExtraction

namespace LinearProgram

open LinkedExpressions

theorem bindingsBound (P : Program) (real : P.realBindings) : P.names.length ≤ P.sharing := by
  induction P with
  | output E => exact Nat.le_refl 0
  | bind w E body ih =>
    obtain ⟨used,realBody⟩ := real
    have previous := ih realBody
    simp only [Program.names,Program.sharing,List.length_cons]
    omega

end LinearProgram

namespace ProgramShapes

open LinkedExpressions TightExpressions

def SharingShape (Q : Program) : Prop :=
  (∃ result, Q = .output result) ∨
  (∃ name part result, Q = .bind name part (.output result) ∧
    ((occurrences result).count name = 2 ∨ (occurrences result).count name = 3)) ∨
  (∃ first second part derived result,
    Q = .bind first part (.bind second derived (.output result)) ∧
    (occurrences result).count second = 2 ∧
    (occurrences derived).count first ≤ 2 ∧
    (if first = second then 0 else (occurrences result).count first) +
      (occurrences derived).count first = 2)

theorem classify (Q : Program) (live : Q.realBindings) (budget : Q.sharing ≤ 2) :
    SharingShape Q := by
  cases Q with
  | output result => exact Or.inl ⟨result,rfl⟩
  | bind first part body =>
    obtain ⟨usingFirst,bodyLive⟩ := live
    cases body with
    | output result =>
      change 2 ≤ (occurrences result).count first at usingFirst
      change 0 + ((occurrences result).count first-1) ≤ 2 at budget
      exact Or.inr (Or.inl ⟨first,part,result,rfl,by omega⟩)
    | bind second derived rest =>
      obtain ⟨usingSecond,restLive⟩ := bodyLive
      have count : rest.names.length ≤ rest.sharing := LinearProgram.bindingsBound _ restLive
      change rest.sharing + (rest.free.count second-1) +
        (((Program.bind second derived rest).free).count first-1) ≤ 2 at budget
      have noMore : rest.names.length = 0 := by omega
      cases rest with
      | bind third thirdPart tail => simp [Program.names] at noMore
      | output result =>
        have secondUses : (occurrences result).count second = 2 := by
          change 2 ≤ (occurrences result).count second at usingSecond
          change 0 + ((occurrences result).count second-1) +
            (((Program.bind second derived (.output result)).free).count first-1) ≤ 2 at budget
          omega
        have firstUses : ((Program.bind second derived (.output result)).free).count first = 2 := by
          change 0 + ((occurrences result).count second-1) +
            (((Program.bind second derived (.output result)).free).count first-1) ≤ 2 at budget
          omega
        simp only [Program.free,Multiset.count_add] at firstUses
        refine Or.inr (Or.inr ⟨first,second,part,derived,result,rfl,secondUses,by omega,?_⟩)
        by_cases same : first = second
        · subst second
          have empty : ((occurrences result).filter (· ≠ first)).count first = 0 := by
            apply Multiset.count_eq_zero.mpr
            intro inFilter
            exact (Multiset.mem_filter.mp inFilter).2 rfl
          rw [empty] at firstUses
          simpa using firstUses
        · rw [filterCountAway _ _ same] at firstUses
          simp only [ite_eq_right same]
          omega

#print axioms classify

end ProgramShapes

namespace OccurrencePool

open TightExpressions LinkedExpressions

def Closed {n width : Nat} (raw : Fin n → BitVec width) (limit : Multiset (Fin n) → Prop)
    (allowed : Multiset (Fin n) → Nat → Finset (BitVec width)) : Prop :=
  (∀ i, raw i ∈ allowed {i} 0) ∧
  (∀ S T a b, limit (S+T) → a+b ≤ 1 →
    ∀ x ∈ allowed S a, ∀ y ∈ allowed T b,
      (x &&& y) ∈ allowed (S+T) (a+b) ∧ (x ||| y) ∈ allowed (S+T) (a+b)) ∧
  (∀ S k, limit S → k+1 ≤ 1 → ∀ x ∈ allowed S k, ~~~x ∈ allowed S (k+1))

theorem wordAllowed {n width : Nat} {raw : Fin n → BitVec width} {limit : Multiset (Fin n) → Prop}
    {allowed : Multiset (Fin n) → Nat → Finset (BitVec width)}
    (closed : Closed raw limit allowed) (downward : ∀ {S T}, S ≤ T → limit T → limit S)
    (E : Expression) (label : Nat → Fin n) (seen : limit ((occurrences E).map label))
    (cap : E.negations ≤ 1) :
    E.wordEval (fun i => raw (label i)) ∈ allowed ((occurrences E).map label) E.negations := by
  induction E with
  | input i => exact closed.1 (label i)
  | binary join p q hp hq =>
    let S := (occurrences p).map label
    let T := (occurrences q).map label
    have whole : limit (S+T) := by simpa [S,T,occurrences,Multiset.map_add] using seen
    have seenP : limit S := downward (le_add_right (le_refl S)) whole
    have seenQ : limit T := downward (le_add_left (le_refl T)) whole
    change p.negations + q.negations ≤ 1 at cap
    have both := closed.2.1 S T _ _ whole cap _ (hp seenP (by omega)) _ (hq seenQ (by omega))
    cases join
    · simpa [Expression.wordEval,Expression.negations,occurrences,S,T,Multiset.map_add] using both.1
    · simpa [Expression.wordEval,Expression.negations,occurrences,S,T,Multiset.map_add] using both.2
  | inverse p ih =>
    change p.negations+1 ≤ 1 at cap
    exact closed.2.2 _ _ seen cap _ (ih seen (by omega))

#print axioms wordAllowed

end OccurrencePool

namespace ProgramWord

open LinkedExpressions TightExpressions

def wordEval {width : Nat} (raw : Nat → BitVec width) : Program → BitVec width
  | .output E => E.wordEval raw
  | .bind w E body => wordEval (Function.update raw w (E.wordEval raw)) body

theorem wordBit {width : Nat} (P : Program) (raw : Nat → BitVec width) (k : Fin width) :
    (wordEval raw P).getLsbD k.val = P.eval (fun p => (raw p).getLsbD k.val) := by
  induction P generalizing raw with
  | output E => exact TightExpressions.wordBit E raw k
  | bind w E body ih =>
    rw [show wordEval raw (.bind w E body) = wordEval (Function.update raw w (E.wordEval raw)) body from rfl,ih]
    simp only [Program.eval]
    congr 1
    funext p
    by_cases same : p = w
    · subst p
      simp only [Function.update_self]
      exact TightExpressions.wordBit E raw k
    · simp [Function.update_of_ne same]

def leaves : Program → Nat
  | .output E => (occurrences E).card
  | .bind _ E body => (occurrences E).card + leaves body

theorem leafBalance (P : Program) (real : P.realBindings) :
    leaves P = P.free.card + P.sharing + P.names.length := by
  induction P with
  | output E => simp [leaves,Program.free,Program.sharing,Program.names]
  | bind w E body ih =>
    obtain ⟨used,bodyReal⟩ := real
    have parts := LinkedExtraction.filter_card body.free w
    simp only [leaves,Program.free,Program.names,Program.sharing,Multiset.card_add,List.length_cons,ih bodyReal]
    omega

theorem leavesBound (P : Program) (real : P.realBindings) (sharing : P.sharing ≤ 2)
    (raw : P.free.card ≤ 7) : leaves P ≤ 11 := by
  rw [leafBalance P real]
  have count := LinearProgram.bindingsBound P real
  omega

#print axioms wordBit
#print axioms leavesBound

end ProgramWord
