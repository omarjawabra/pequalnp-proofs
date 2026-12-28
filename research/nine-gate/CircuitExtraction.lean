import WireSharing
import SquareLift

/-! Read a circuit backwards from its output. Drop dead gates, inline
single uses, and preserve multiple uses with a live binding. -/
namespace CircuitExtraction
open PEqualNP.CircuitLowerBounds TightExpressions LinkedExpressions
open SquareLift

/-- A gate with nonempty, earlier inputs. A NOT only needs its first input.
    Binary gates are allowed to read the same wire twice. -/
inductive Regular (w : Nat) : Gate → Prop where
  | and₁ {i} : i < w → Regular w ⟨.and,[i]⟩
  | or₁ {i} : i < w → Regular w ⟨.or,[i]⟩
  | and₂ {i j} : i < w → j < w → Regular w ⟨.and,[i,j]⟩
  | or₂ {i j} : i < w → j < w → Regular w ⟨.or,[i,j]⟩
  | neg {i tail} : i < w → Regular w ⟨.not,i :: tail⟩

def Ordered (n : Nat) (gs : List Gate) :=
  ∀ l g r, gs = l ++ g :: r → Regular (n + l.length) g

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

def reads (g : Gate) : Finset Nat :=
  (if isNot g then g.inputs.take 1 else g.inputs).toFinset

def expand (w : Nat) (g : Gate) (s : Finset Nat) :=
  if w ∈ s then s.erase w ∪ reads g else s

/-- The input wires reachable from a requested set of output wires. -/
def trace (n : Nat) : List Gate → Finset Nat → Finset Nat
  | [], s => s
  | g :: gs, s => expand n g (trace (n+1) gs s)

def support (n : Nat) (C : Circuit) := trace n C.gates {C.output}

theorem traceLast (n : Nat) (gs : List Gate) (g : Gate) (s : Finset Nat) :
    trace n (gs ++ [g]) s = trace n gs (expand (n+gs.length) g s) := by
  induction gs generalizing n with
  | nil => simp [trace]
  | cons t ts ih =>
    simp only [List.cons_append,trace,ih,List.length_cons]
    rw [show n+1+ts.length = n+(ts.length+1) by omega]

theorem expression {w : Nat} {g : Gate} (ok : Regular w g) :
    ∃ G : Expression, G.vars = reads g ∧ (∀ i ∈ G.vars, i < w) ∧
      (occurrences G).card + (isNot g).toNat ≤ 2 ∧ G.negations = (isNot g).toNat ∧
      ∀ x, G.eval x = g.op.eval (g.inputs.map x) := by
  cases ok with
  | @and₁ i h | @or₁ i h =>
    exact ⟨.input i, by simp [reads,isNot,Expression.vars,occurrences,h,Expression.negations,
      Expression.eval,GateOp.eval]⟩
  | @and₂ i j a b =>
    exact ⟨.binary false (.input i) (.input j), by
      simp [reads,isNot,Expression.vars,occurrences,a,b,Expression.negations,
        Expression.eval,GateOp.eval]⟩
  | @or₂ i j a b =>
    exact ⟨.binary true (.input i) (.input j), by
      simp [reads,isNot,Expression.vars,occurrences,a,b,Expression.negations,
        Expression.eval,GateOp.eval]⟩
  | @neg i tail h =>
    exact ⟨.inverse (.input i), by simp [reads,isNot,Expression.vars,occurrences,h,
      Expression.negations,Expression.eval,GateOp.eval]⟩

def env (x : List Bool) (i : Nat) := x.getD i false

theorem appendEnv (x : List Bool) (g : Gate) :
    env (step x g) = Function.update (env x) x.length (g.op.eval (g.inputs.map (env x))) := by
  funext k
  by_cases eq : k = x.length
  · subst k
    rw [Function.update_self]
    unfold env step
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (le_refl _)]
    simp
  rw [Function.update_of_ne eq]
  unfold env step
  by_cases lt : k < x.length
  · exact List.getD_append _ _ _ _ lt
  · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]

theorem runLength (gs : List Gate) (x : List Bool) :
    (gs.foldl step x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [ih,step]; omega

theorem extraction {n : Nat} (gs : List Gate) (ordered : Ordered n gs)
    (p : Program) (real : p.realBindings)
    (within : ∀ i ∈ p.free, i < n+gs.length)
    (apart : ∀ i ∈ p.names, n+gs.length ≤ i) :
    ∃ Q : Program, Q.realBindings ∧ (∀ i ∈ Q.names, n ≤ i) ∧ (∀ i ∈ Q.free, i < n) ∧
      Q.free.toFinset = trace n gs p.free.toFinset ∧
      Q.free.card + Q.sharing + gs.countP isNot ≤ p.free.card + p.sharing + gs.length ∧
      Q.negations ≤ p.negations + gs.countP isNot ∧
      ∀ x : List Bool, x.length = n → Q.eval (env x) = p.eval (env (gs.foldl step x)) := by
  induction gs using List.reverseRecOn generalizing p with
  | nil => exact ⟨p,real,apart,within,rfl,by simp,by simp,fun _ _ => rfl⟩
  | append_singleton gs g ih =>
    let o := n+gs.length
    have last : Regular o g := ordered gs g [] rfl
    have earlier : Ordered n gs := by
      intro l t r eq
      exact ordered l t (r ++ [g]) (by rw [eq]; simp)
    have high (i : Nat) (hi : i ∈ p.names) : o < i := by
      have a := apart i hi
      simp only [List.length_append,List.length_singleton] at a
      unfold o
      omega
    have low (i : Nat) (hi : i ∈ p.free) (diff : i ≠ o) : i < o := by
      have a := within i hi
      simp only [List.length_append,List.length_singleton] at a
      unfold o at *
      omega
    have cost : (gs ++ [g]).countP isNot = gs.countP isNot + (isNot g).toNat := by
      cases test : isNot g <;> simp [List.countP_append,test]
    rw [traceLast,cost,List.length_append,List.length_singleton]
    by_cases active : o ∈ p.free
    · obtain ⟨G,parts,before,size,signs,eval⟩ := expression last
      have fresh : o ∉ p.names := fun mem => (Nat.lt_irrefl o) (high o mem)
      have separate : ∀ i ∈ p.names, i ∉ G.vars :=
        fun i hi hj => (Nat.lt_asymm (high i hi)) (before i hj)
      obtain ⟨B,good,names,free,weight,neg,meaning⟩ :=
        LinkedExtraction.replacement p G o fresh separate active real
      have scope : ∀ i ∈ B.free, i < o := by
        intro i hi
        rw [free,Multiset.mem_add] at hi
        rcases hi with saved | child
        · exact low i (Multiset.mem_filter.mp saved).1 (Multiset.mem_filter.mp saved).2
        · exact before i (by rw [←occurrenceSet]; exact Multiset.mem_toFinset.mpr child)
      have retained : ∀ i ∈ B.names, o ≤ i := by
        intro i hi
        rcases names i hi with eq | earlierName
        · exact eq.ge
        · exact (high i earlierName).le
      obtain ⟨Q,live,bound,raw,supportQ,capQ,signQ,evalQ⟩ := ih earlier B good scope retained
      have varsB : B.free.toFinset = expand o g p.free.toFinset := by
        rw [free,Multiset.toFinset_add,occurrenceSet,parts,expand,ite_eq_left (Multiset.mem_toFinset.mpr active)]
        ext i
        simp [and_comm]
      refine ⟨Q,live,bound,raw,supportQ.trans (congrArg (trace n gs) varsB),by omega,by omega,?_⟩
      intro x len
      rw [evalQ x len,meaning,List.foldl_append,List.foldl_cons,List.foldl_nil,appendEnv,
        runLength,len,eval]
    · have scope : ∀ i ∈ p.free, i < o := fun i hi => low i hi (fun eq => active (eq ▸ hi))
      obtain ⟨Q,good,names,raw,vars,cap,sign,eval⟩ :=
        ih earlier p real scope (fun i hi => (high i hi).le)
      have unused : o ∉ p.free.toFinset := by simpa using active
      have one : (isNot g).toNat ≤ 1 := by cases isNot g <;> decide
      refine ⟨Q,good,names,raw,?_,by omega,by omega,?_⟩
      · rwa [expand,ite_eq_right unused]
      · intro x len
        rw [eval x len,List.foldl_append,List.foldl_cons,List.foldl_nil,appendEnv,runLength,len]
        apply ColumnPolarity.progAgrees
        intro i hi
        exact (Function.update_of_ne (scope i hi).ne _ _).symm

theorem decompose {n : Nat} (C : Circuit) (ordered : Ordered n C.gates)
    (output : C.output < n+C.size) :
    ∃ B : Program, B.realBindings ∧ B.free.Nodup ∧ (∀ i ∈ B.names, n ≤ i) ∧
      (∀ i ∈ B.free, i < n) ∧ B.free.toFinset = support n C ∧
      B.free.card + B.sharing + C.gates.countP isNot ≤ 1+C.size ∧
      B.negations ≤ C.gates.countP isNot ∧
      ∀ x : List Bool, x.length = n → B.eval (env x) = C.eval x := by
  let P := Program.output (.input C.output)
  have within : ∀ i ∈ P.free, i < n+C.gates.length := by
    simpa [P,Program.free,occurrences,Circuit.size] using output
  obtain ⟨Q,live,names,raw,vars,cap,neg,meaning⟩ :=
    extraction C.gates ordered P trivial within (by simp [P,Program.names])
  obtain ⟨B,real,nd,high,same,measure,signs,eval⟩ := LinearProgram.normalize n Q live raw names
  refine ⟨B,real,nd,high,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact raw i (Multiset.mem_toFinset.mp (same ▸ Multiset.mem_toFinset.mpr hi :
      i ∈ Q.free.toFinset))
  · simpa [support,P,Program.free,occurrences] using same.trans vars
  · rw [measure]
    simpa [P,Program.free,occurrences,Program.sharing,Circuit.size] using cap
  · rw [signs]
    simpa [P,Program.negations,Expression.negations] using neg
  · intro x hx
    rw [eval,meaning x hx]
    rfl

#print axioms decompose
end CircuitExtraction
