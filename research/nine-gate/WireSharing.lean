import ColumnPolarity

/-! Inlining single-use wires and sharing repeated raw inputs. -/
namespace TightExpressions

def Expression.substitute (source : Expression) (wire : Nat) (image : Expression) : Expression :=
  match source with
  | .input i => if i = wire then image else .input i
  | .binary join p q => .binary join (p.substitute wire image) (q.substitute wire image)
  | .inverse p => .inverse (p.substitute wire image)

theorem substituteEvaluation (f image : Expression) (wire : Nat) (x : Nat → Bool) :
    (f.substitute wire image).eval x = f.eval (Function.update x wire (image.eval x)) := by
  induction f with
  | input i =>
    by_cases h : i = wire
    · subst i
      simp [Expression.substitute, Expression.eval]
    · simp [Expression.substitute, Expression.eval, h]
  | binary op p q hp hq => simp [Expression.substitute, Expression.eval, hp, hq]
  | inverse p ih => simp [Expression.substitute, Expression.eval, ih]

end TightExpressions

namespace LinkedExpressions

open TightExpressions

theorem occurrenceSet (f : Expression) : (occurrences f).toFinset = f.vars := by
  induction f with
  | input p => simp [occurrences,Expression.vars]
  | binary join p q hp hq => simp [occurrences,Expression.vars,hp,hq]
  | inverse p ih => exact ih

theorem substituteOccurrences (f G : Expression) (o : Nat) :
    occurrences (f.substitute o G) = (occurrences f).filter (· ≠ o) + (occurrences f).count o • occurrences G := by
  induction f with
  | input p =>
    by_cases same : p = o
    · subst p
      simp [Expression.substitute,occurrences]
    · simp [Expression.substitute,occurrences,same,Ne.symm same,Multiset.filter_singleton]
  | binary join p q hp hq =>
    simp only [Expression.substitute,occurrences,hp,hq,Multiset.filter_add,Multiset.count_add,add_nsmul]
    ac_rfl
  | inverse p ih => exact ih

theorem substituteSigns (f G : Expression) (o : Nat) :
    (f.substitute o G).negations = f.negations + (occurrences f).count o * G.negations := by
  induction f with
  | input p =>
    by_cases same : p = o
    · subst p
      simp [Expression.substitute,occurrences,Expression.negations]
    · simp [Expression.substitute,occurrences,Expression.negations,same,Ne.symm same]
  | binary join p q hp hq =>
    simp only [Expression.substitute,Expression.negations,occurrences,hp,hq,Multiset.count_add,Nat.add_mul]
    omega
  | inverse p ih =>
    simp only [Expression.substitute,Expression.negations,occurrences,ih]
    omega

def Program.substitute (o : Nat) (G : Expression) : Program → Program
  | .output E => .output (E.substitute o G)
  | .bind w E body => .bind w (E.substitute o G) (body.substitute o G)

theorem substituteNames (p : Program) (o : Nat) (G : Expression) :
    (p.substitute o G).names = p.names := by
  induction p with
  | output E => rfl
  | bind w E body ih => simp [Program.substitute,Program.names,ih]

theorem substituteEval (p : Program) (o : Nat) (G : Expression)
    (fresh : o ∉ p.names) (separate : ∀ w ∈ p.names, w ∉ G.vars) (x : Nat → Bool) :
    (p.substitute o G).eval x = p.eval (Function.update x o (G.eval x)) := by
  induction p generalizing x with
  | output E => exact substituteEvaluation E G o x
  | bind w E body ih =>
    have diff : o ≠ w := fun eq => fresh (by simp [Program.names,eq])
    have freshBody : o ∉ body.names := fun mem => fresh (List.mem_cons_of_mem _ mem)
    have disjointBody : ∀ j ∈ body.names, j ∉ G.vars := fun j mem => separate j (List.mem_cons_of_mem _ mem)
    have notRead : w ∉ G.vars := separate w (by simp [Program.names])
    change (body.substitute o G).eval (Function.update x w ((E.substitute o G).eval x)) = _
    rw [ih freshBody disjointBody,substituteEvaluation]
    let value := E.eval (Function.update x o (G.eval x))
    have same : G.eval (Function.update x w value) = G.eval x := by
      apply evalCongr
      intro i hi
      have ne : i ≠ w := fun eq => notRead (eq ▸ hi)
      rw [Function.update_of_ne ne]
    rw [same]
    change body.eval (Function.update (Function.update x w value) o (G.eval x)) =
      body.eval (Function.update (Function.update x o (G.eval x)) w value)
    rw [Function.update_comm diff.symm]

theorem filterAvoids (b : Nat) (M : Multiset Nat) (absent : b ∉ M) :
    M.filter (· ≠ b) = M := by
  apply Multiset.filter_eq_self.mpr
  intro i hi eq
  exact absent (eq ▸ hi)

theorem substituteFree (p : Program) (o : Nat) (G : Expression)
    (fresh : o ∉ p.names) (separate : ∀ w ∈ p.names, w ∉ G.vars) :
    (p.substitute o G).free = p.free.filter (· ≠ o) + p.free.count o • occurrences G := by
  induction p with
  | output E => exact substituteOccurrences E G o
  | bind w E body ih =>
    have diff : o ≠ w := fun eq => fresh (by simp [Program.names,eq])
    have freshBody : o ∉ body.names := fun mem => fresh (List.mem_cons_of_mem _ mem)
    have disjointBody : ∀ j ∈ body.names, j ∉ G.vars := fun j mem => separate j (List.mem_cons_of_mem _ mem)
    have notRead : w ∉ occurrences G := by
      intro seen
      exact separate w (by simp [Program.names]) (by rw [←occurrenceSet]; exact Multiset.mem_toFinset.mpr seen)
    simp only [Program.substitute,Program.free,substituteOccurrences,ih freshBody disjointBody,
      Multiset.filter_add,Multiset.filter_nsmul,filterAvoids w _ notRead,Multiset.count_add,
      filterCountAway o w diff,add_nsmul]
    rw [Multiset.filter_comm (p:=fun i => i ≠ o) (fun i => i ≠ w) body.free]
    ac_rfl

theorem substituteNegations (p : Program) (o : Nat) (G : Expression)
    (fresh : o ∉ p.names) :
    (p.substitute o G).negations = p.negations + p.free.count o * G.negations := by
  induction p with
  | output E => exact substituteSigns E G o
  | bind w E body ih =>
    have diff : o ≠ w := fun eq => fresh (by simp [Program.names,eq])
    have freshBody : o ∉ body.names := fun mem => fresh (List.mem_cons_of_mem _ mem)
    simp only [Program.substitute,Program.negations,Program.free,substituteSigns,ih freshBody,
      Multiset.count_add,filterCountAway o w diff,Nat.add_mul]
    omega

theorem substituteCount (p : Program) (o w : Nat) (G : Expression)
    (fresh : o ∉ p.names) (separate : ∀ i ∈ p.names, i ∉ G.vars)
    (different : w ≠ o) (absent : w ∉ G.vars) :
    (p.substitute o G).free.count w = p.free.count w := by
  have none : w ∉ occurrences G := by simpa [←occurrenceSet] using absent
  rw [substituteFree p o G fresh separate,Multiset.count_add,filterCountAway _ _ different,
    Multiset.count_nsmul,Multiset.count_eq_zero.mpr none,Nat.mul_zero,Nat.add_zero]

theorem substituteSharing (p : Program) (o : Nat) (G : Expression)
    (fresh : o ∉ p.names) (separate : ∀ i ∈ p.names, i ∉ G.vars) :
    (p.substitute o G).sharing = p.sharing ∧
      (p.realBindings → (p.substitute o G).realBindings) := by
  induction p with
  | output E => simp [Program.substitute,Program.sharing,Program.realBindings]
  | bind w E body ih =>
    have diff : w ≠ o := fun eq => fresh (by simp [Program.names,eq])
    have bodyFresh : o ∉ body.names := fun mem => fresh (List.mem_cons_of_mem _ mem)
    have bodySeparate : ∀ j ∈ body.names, j ∉ G.vars := fun j mem => separate j (List.mem_cons_of_mem _ mem)
    have skip : w ∉ G.vars := separate w (by simp [Program.names])
    have count := substituteCount body o w G bodyFresh bodySeparate diff skip
    obtain ⟨same,part⟩ := ih bodyFresh bodySeparate
    simp only [Program.substitute,Program.sharing,Program.realBindings,count,same,true_and]
    exact fun ⟨size,legal⟩ => ⟨size,part legal⟩

end LinkedExpressions

namespace LinkedExtraction

open TightExpressions LinkedExpressions

theorem replacement (p : Program) (G : Expression) (o : Nat)
    (fresh : o ∉ p.names) (separate : ∀ i ∈ p.names, i ∉ G.vars)
    (present : o ∈ p.free) (real : p.realBindings) :
    ∃ B : Program, B.realBindings ∧
      (∀ i ∈ B.names, i = o ∨ i ∈ p.names) ∧
      B.free = p.free.filter (· ≠ o) + occurrences G ∧
      B.free.card + B.sharing + 1 = p.free.card + p.sharing + (occurrences G).card ∧
      B.negations = p.negations + G.negations ∧
      ∀ x, B.eval x = p.eval (Function.update x o (G.eval x)) := by
  have countPos := Multiset.count_pos.mpr present
  have card := filter_card p.free o
  by_cases count : p.free.count o = 1
  · have shared := substituteSharing p o G fresh separate
    have vars := substituteFree p o G fresh separate
    have signs := substituteNegations p o G fresh
    let B := p.substitute o G
    have bvars : B.free = p.free.filter (· ≠ o) + occurrences G := by simpa [B,count] using vars
    refine ⟨B,shared.2 real,?_,bvars,?_,?_, substituteEval p o G fresh separate⟩
    · intro i hi
      exact Or.inr (by simpa only [B,substituteNames] using hi)
    · rw [bvars,Multiset.card_add]
      change _ + (p.substitute o G).sharing + 1 = _
      rw [shared.1]
      omega
    · simpa only [B,count,Nat.one_mul] using signs
  · let B := Program.bind o G p
    have bvars : B.free = p.free.filter (· ≠ o) + occurrences G := add_comm _ _
    refine ⟨B,⟨by omega,real⟩,?_,bvars,?_,?_,fun _ => rfl⟩
    · intro i hi
      exact List.mem_cons.mp hi
    · rw [bvars,Multiset.card_add]
      change _ + (p.sharing + (p.free.count o - 1)) + 1 = _
      omega
    · exact Nat.add_comm _ _

end LinkedExtraction

namespace LinearProgram

open TightExpressions LinkedExpressions

theorem shareRepeated (n : Nat) (P : Program) (real : P.realBindings)
    (raw : ∀ i ∈ P.free, i < n) (bound : ∀ i ∈ P.names, n ≤ i)
    (o : Nat) (multiplicity : 2 ≤ P.free.count o) :
    ∃ B : Program, B.realBindings ∧
      (∀ i ∈ B.names, n ≤ i) ∧ B.free.toFinset = P.free.toFinset ∧ B.free.card < P.free.card ∧
      B.free.card + B.sharing = P.free.card + P.sharing ∧ B.negations = P.negations ∧
      ∀ x, B.eval x = P.eval x := by
  classical
  have used : o ∈ P.free := Multiset.count_pos.mp (by omega)
  have old := raw o used
  have fresh : o ∉ P.names := fun m => by have h := bound o m; omega
  let q := P.names.toFinset.sup id + n + 1
  have high : n ≤ q := by dsimp [q]; omega
  have qFresh : q ∉ P.names := by
    intro m
    have low : q ≤ P.names.toFinset.sup id := Finset.le_sup (f:=id) (List.mem_toFinset.mpr m)
    dsimp [q] at low
    omega
  have qRaw : q ∉ P.free := fun m => by have low := raw q m; omega
  have oq : o ≠ q := by omega
  let G := Expression.input q
  let mid := P.substitute o G
  have avoid : ∀ i ∈ P.names, i ∉ G.vars := by
    intro i hi mem
    have equality : i = q := by simpa [G,Expression.vars] using mem
    exact qFresh (equality ▸ hi)
  have midFree : mid.free = P.free.filter (· ≠ o) + P.free.count o • ({q} : Multiset Nat) :=
    substituteFree P o G fresh avoid
  have midUses : mid.free.count q = P.free.count o := by
    rw [midFree,Multiset.count_add,filterCountAway _ _ oq.symm,Multiset.count_eq_zero.mpr qRaw,
      Multiset.count_nsmul,Multiset.count_singleton_self,Nat.mul_one,Nat.zero_add]
  have saved := substituteSharing P o G fresh avoid
  have midSign : mid.negations = P.negations := by
    simpa [mid,G,Expression.negations] using substituteNegations P o G fresh
  let B := Program.bind q (.input o) mid
  have shape : B.free = {o} + P.free.filter (· ≠ o) := by
    change {o} + mid.free.filter (· ≠ q) = _
    rw [midFree,Multiset.filter_add,Multiset.filter_nsmul]
    have separate : q ∉ P.free.filter (· ≠ o) := fun h => qRaw (Multiset.mem_filter.mp h).1
    rw [filterAvoids q _ separate]
    simp [Multiset.filter_singleton]
  have count := LinkedExtraction.filter_card P.free o
  have length : B.free.card = 1 + (P.free.filter (· ≠ o)).card := by
    rw [shape,Multiset.card_add,Multiset.card_singleton]
  refine ⟨B,⟨by rwa [midUses],saved.2 real⟩,?_,?_,by omega,?_,?_,?_⟩
  · intro i mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact high
    · apply bound i
      simpa only [mid,substituteNames] using earlier
  · rw [shape,Multiset.toFinset_add]
    ext i
    by_cases eq : i = o
    · subst i; simp [used]
    · simp [eq]
  · change B.free.card + (mid.sharing + (mid.free.count q - 1)) = _
    rw [length,midUses,saved.1]
    omega
  · change 0 + mid.negations = _
    simpa using midSign
  · intro x
    change (P.substitute o G).eval (Function.update x q (x o)) = P.eval x
    rw [substituteEval P o G fresh avoid]
    change P.eval (Function.update (Function.update x q (x o)) o
      (Function.update x q (x o) q)) = P.eval x
    rw [Function.update_self]
    apply ColumnPolarity.progAgrees
    intro i hi
    by_cases eq : i = o
    · subst i
      rw [Function.update_self]
    · have diff : i ≠ q := fun equality => qRaw (equality ▸ hi)
      rw [Function.update_of_ne eq,Function.update_of_ne diff]

theorem normalize (n : Nat) (P : Program) (real : P.realBindings)
    (raw : ∀ i ∈ P.free, i < n) (bound : ∀ i ∈ P.names, n ≤ i) :
    ∃ B : Program, B.realBindings ∧ B.free.Nodup ∧ (∀ i ∈ B.names, n ≤ i) ∧
      B.free.toFinset = P.free.toFinset ∧ B.free.card+B.sharing = P.free.card+P.sharing ∧
      B.negations = P.negations ∧ ∀ x, B.eval x = P.eval x := by
  classical
  by_cases unique : P.free.Nodup
  · exact ⟨P,real,unique,bound,rfl,rfl,rfl,fun _ => rfl⟩
  · rw [Multiset.nodup_iff_count_le_one] at unique
    push Not at unique
    obtain ⟨o,more⟩ := unique
    obtain ⟨Q,realQ,names,support,less,cost,signs,eval⟩ :=
      shareRepeated n P real raw bound o (by omega)
    have rawQ (i : Nat) (hi : i ∈ Q.free) : i < n := by
      have m := Multiset.mem_toFinset.mpr hi
      rw [support] at m
      exact raw i (Multiset.mem_toFinset.mp m)
    obtain ⟨B,realB,uniqueB,namesB,supportB,costB,signsB,evalB⟩ :=
      normalize n Q realQ rawQ names
    refine ⟨B,realB,uniqueB,namesB,supportB.trans support,costB.trans cost,signsB.trans signs,?_⟩
    intro x
    exact (evalB x).trans (eval x)
termination_by P.free.card

#print axioms normalize
end LinearProgram
