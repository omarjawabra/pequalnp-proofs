import ColumnCases

/-! A shared bank of at most five ORs on four column indicators. -/
namespace FourMasks

abbrev Op := Nat × Nat
def merge (xs : List Nat) (op : Op) := xs ++ [xs.getD op.1 0 ||| xs.getD op.2 0]
def masks (ops : List Op) := ops.foldl merge [1,2,4,8]
def hard : List Nat := [3,5,6,7,9,10,11,12,13,14]
def triples : List Nat := [7,11,13,14]

def covers (l : List Nat) (ops : List Op) : Prop :=
  ops.length = 5 ∧ ∀ m ∈ l, m ∈ masks ops

def check : List (List Nat) → List (List Op) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | l :: ls, ops :: rest =>
    ((l == triples) || (ops.length == 5 && l.all (fun m => (masks ops).contains m))) &&
      check ls rest

theorem checked (ls : List (List Nat)) (ops : List (List Op)) (h : check ls ops = true) :
    ∀ l ∈ ls, l = triples ∨ ∃ p, covers l p := by
  induction ls generalizing ops with
  | nil => simp
  | cons l ls ih =>
    cases ops with
    | nil => simp [check] at h
    | cons p ps =>
      simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,
        List.contains_iff_mem] at h
      rw [List.forall_mem_cons]
      exact ⟨h.1.imp_right (fun hp => ⟨p,hp⟩),ih ps h.2⟩

end FourMasks
