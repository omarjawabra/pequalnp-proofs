import CircuitExtraction

/-! Constant propagation for gates of fan-in at most two. A signal is
constant if its value agrees on all Boolean inputs of length ten. -/
namespace CircuitExtraction
open PEqualNP.CircuitLowerBounds SquareLift

def Allowed (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def signal (gs : List Gate) (p : Nat) (x : List Bool) := env (gs.foldl step x) p

def fixedValue (f : List Bool → Bool) := ∃ b, ∀ x : List Bool, x.length = 10 → f x = b

def varying (gs : List Gate) (p : Nat) := ¬ fixedValue (signal gs p)

theorem inside {gs : List Gate} {p : Nat} (h : varying gs p) : p < 10+gs.length := by
  by_contra beyond
  apply h
  refine ⟨false,fun x hx => ?_⟩
  exact List.getD_eq_default _ _ (by rw [runLength,hx]; omega)

def gateValue (gs : List Gate) (g : Gate) (x : List Bool) :=
  g.op.eval (g.inputs.map fun p => signal gs p x)

def usable (gs : List Gate) (g : Gate) :=
  ∃ h : Gate, Regular (10+gs.length) h ∧ Allowed h ∧ reads h ⊆ reads g ∧
    (∀ p ∈ reads h, varying gs p) ∧ (isNot h).toNat ≤ (isNot g).toNat ∧
    ∀ x : List Bool, x.length = 10 → ∀ y : List Bool,
      (∀ p ∈ reads h, env y p = signal gs p x) →
      h.op.eval (h.inputs.map (env y)) = gateValue gs g x

theorem copyInput {gs : List Gate} {g : Gate} {i : Nat} (hi : i ∈ reads g)
    (live : ¬ fixedValue (gateValue gs g))
    (eq : ∀ x : List Bool, x.length = 10 → gateValue gs g x = signal gs i x) :
    usable gs g := by
  have var : varying gs i := by
    rintro ⟨b,h⟩
    exact live ⟨b,fun x hx => (eq x hx).trans (h x hx)⟩
  refine ⟨⟨.and,[i]⟩,.and₁ (inside var),by simp [Allowed],?_,?_,Nat.zero_le _,?_⟩
  · simpa [reads,isNot] using hi
  · simpa [reads,isNot] using var
  · intro x hx y agree
    rw [eq x hx]
    simpa [GateOp.eval] using agree i (by simp [reads,isNot])

theorem simplifyGate {gs : List Gate} {g : Gate} (fan : Allowed g)
    (live : ¬ fixedValue (gateValue gs g)) : usable gs g := by
  obtain ⟨op,ins⟩ := g
  obtain ⟨ok,len⟩ := fan
  change op = .and ∨ op = .or ∨ op = .not at ok
  change ins.length ≤ 2 at len
  rcases ins with _ | ⟨i,tail⟩
  · exact (live ⟨op.eval [],fun _ _ => rfl⟩).elim
  rcases ok with rfl | rfl | rfl
  · rcases tail with _ | ⟨j,rest⟩
    · exact copyInput (i := i) (by simp [reads,isNot]) live (by simp [gateValue,GateOp.eval])
    have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
    subst rest
    by_cases a : fixedValue (signal gs i)
    · obtain ⟨b,h⟩ := a
      cases b
      · exact (live ⟨false,fun x hx => by simp [gateValue,GateOp.eval,h x hx]⟩).elim
      · exact copyInput (i := j) (by simp [reads,isNot]) live
          (fun x hx => by simp [gateValue,GateOp.eval,h x hx])
    by_cases b : fixedValue (signal gs j)
    · obtain ⟨v,h⟩ := b
      cases v
      · exact (live ⟨false,fun x hx => by simp [gateValue,GateOp.eval,h x hx]⟩).elim
      · exact copyInput (i := i) (by simp [reads,isNot]) live
          (fun x hx => by simp [gateValue,GateOp.eval,h x hx])
    refine ⟨_,.and₂ (inside a) (inside b),by simp [Allowed],Finset.Subset.refl _,?_,le_rfl,?_⟩
    · simp [reads,isNot,varying,a,b]
    · intro x _ y agree
      simp [gateValue,agree i (by simp [reads,isNot]),agree j (by simp [reads,isNot])]
  · rcases tail with _ | ⟨j,rest⟩
    · exact copyInput (i := i) (by simp [reads,isNot]) live (by simp [gateValue,GateOp.eval])
    have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
    subst rest
    by_cases a : fixedValue (signal gs i)
    · obtain ⟨b,h⟩ := a
      cases b
      · exact copyInput (i := j) (by simp [reads,isNot]) live
          (fun x hx => by simp [gateValue,GateOp.eval,h x hx])
      · exact (live ⟨true,fun x hx => by simp [gateValue,GateOp.eval,h x hx]⟩).elim
    by_cases b : fixedValue (signal gs j)
    · obtain ⟨v,h⟩ := b
      cases v
      · exact copyInput (i := i) (by simp [reads,isNot]) live
          (fun x hx => by simp [gateValue,GateOp.eval,h x hx])
      · exact (live ⟨true,fun x hx => by simp [gateValue,GateOp.eval,h x hx]⟩).elim
    refine ⟨_,.or₂ (inside a) (inside b),by simp [Allowed],Finset.Subset.refl _,?_,le_rfl,?_⟩
    · simp [reads,isNot,varying,a,b]
    · intro x _ y agree
      simp [gateValue,agree i (by simp [reads,isNot]),agree j (by simp [reads,isNot])]
  · have var : varying gs i := by
      rintro ⟨b,h⟩
      exact live ⟨!b,fun x hx => by simp [gateValue,GateOp.eval,h x hx]⟩
    refine ⟨⟨.not,[i]⟩,.neg (inside var),by simp [Allowed],by simp [reads,isNot],
      by simpa [reads,isNot] using var,le_rfl,?_⟩
    intro x _ y agree
    simp [gateValue,GateOp.eval,agree i (by simp [reads,isNot])]

end CircuitExtraction
