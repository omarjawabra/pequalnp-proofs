import SingleBinding

namespace ColumnPolarity
open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables

abbrev two (u v : Nat) (F G E : Expression) := Program.bind u F (.bind v G (.output E))
abbrev tail (v : Nat) (G E : Expression) := Program.bind v G (.output E)
abbrev state (u : Nat) (F : Expression) (label : Nat → Fin 7) (j : Fin 4) (i : Fin 5) :=
  Function.update (input label j i) u (F.eval (input label j i))

theorem restOnly {v : Nat} {G E : Expression} {p : Nat}
    (single : (tail v G E).free.count p = 1) (part : p ∈ occurrences G)
    {x y : Env} (same : ∀ q ∈ (tail v G E).free, q ≠ p → x q = y q)
    {a b : Bool} (ab : a = b) :
    E.eval (Function.update x v a) = E.eval (Function.update y v b) := by
  apply agrees
  intro q h
  by_cases eq : q = v
  · subst q; simp [ab]
  · rw [Function.update_of_ne eq,Function.update_of_ne eq]
    have mem : q ∈ (occurrences E).filter (· ≠ v) := Multiset.mem_filter.mpr ⟨h,eq⟩
    apply same q (Multiset.mem_add.mpr (Or.inr mem))
    rintro rfl
    have l := Multiset.count_pos.mpr part
    have r := Multiset.count_pos.mpr mem
    simp only [Program.free,Multiset.count_add] at single
    omega

theorem restSign {v : Nat} {G E : Expression} {p : Nat} {ι : Type} {x y : ι → Env}
    (single : (tail v G E).free.count p = 1) (part : p ∈ occurrences G)
    (vary : changes (tail v G E).free p x y)
    (bad : ¬ Ordered (fun i => (tail v G E).eval (x i)) (fun i => (tail v G E).eval (y i)))
    (cap : G.negations + E.negations ≤ 1) :
    G.negations = 0 ∧ E.negations = 1 := by
  suffices E.negations ≠ 0 by omega
  intro pos
  have eq (i : ι) := restOnly single part (x := x i) (y := y i)
    (fun q h => (vary i q h).2) (rfl : G.eval (y i) = _)
  let H (i : ι) (b : Bool) := E.eval (Function.update (x i) v b)
  have inc (i : ι) (b c : Bool) (h : b ≤ c) : H i b ≤ H i c := by
    apply mono E pos
    intro q _
    by_cases e : q = v <;> simp [e,h]
  have vg : changes (occurrences G) p x y :=
    fun i q h => vary i q (Multiset.mem_add.mpr (Or.inl h))
  have g : (occurrences G).count p ≤ 1 := by rw [tail,Program.free,Multiset.count_add] at single; omega
  apply bad
  rcases unate G p g vg with le | ge
  · left; intro i; exact (inc i _ _ (le i)).trans (eq i).le
  · right; intro i; exact (eq i).ge.trans (inc i _ _ (ge i))

theorem lastUnate {v : Nat} {G E : Expression} {p : Nat} {ι : Type} {x y : ι → Env}
    (single : (tail v G E).free.count p = 1)
    (vary : changes (tail v G E).free p x y)
    (bad : ¬ Ordered (fun i => (tail v G E).eval (x i)) (fun i => (tail v G E).eval (y i))) :
    p ∈ occurrences G := by
  by_contra absent
  have hp := Multiset.count_pos.mp (show 0 < (tail v G E).free.count p by omega)
  have ne := (Multiset.mem_filter.mp ((Multiset.mem_add.mp hp).resolve_left absent)).2
  simp only [Program.free,Multiset.count_add,filterCountAway _ _ ne,
    Multiset.count_eq_zero.mpr absent,Nat.zero_add] at single
  apply bad
  apply unate E p single.le (x := fun i => Function.update (x i) v (G.eval (x i)))
    (y := fun i => Function.update (y i) v (G.eval (y i)))
  intro i q h
  by_cases eq : q = v
  · have same : G.eval (x i) = G.eval (y i) :=
      agrees G fun r hr => (vary i r (Multiset.mem_add.mpr (Or.inl hr))).2
        (by rintro rfl; contradiction)
    subst q; simp [same]
  · simpa only [Function.update_of_ne eq] using
      vary i q (Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨h,eq⟩)))

def response (u v : Nat) (E : Expression) (a b : Bool) : Bool :=
  E.eval (Function.update (Function.update (fun _ => false) u a) v b)

/-- When the first binding feeds the second, at most one direct read
remains in the output. The two responses are then ordered pointwise. -/
theorem responseOrder {u v : Nat} {F G E : Expression}
    (live : (two u v F G E).realBindings) (budget : (two u v F G E).sharing ≤ 2)
    (used : u ∈ occurrences G) : Ordered (response u v E false) (response u v E true) := by
  by_cases same : u = v
  · subst v; left; intro b; simp [response]
  obtain ⟨first,second,_⟩ := live
  have pos := Multiset.count_pos.mpr used
  simp only [Program.sharing,Program.free,Multiset.count_add,
    filterCountAway _ _ same] at budget
  change 2 ≤ (occurrences E).count v at second
  have count : (occurrences E).count u ≤ 1 := by omega
  apply unate E u count (x := fun b => Function.update (Function.update (fun _ => false) u false) v b)
    (y := fun b => Function.update (Function.update (fun _ => false) u true) v b)
  intro b q _
  by_cases eq : q = v <;> by_cases h : q = u <;> simp [eq,h,same]

theorem noReversal (H : Bool → Bool → Bool) (a b : Bool)
    (related : a = b ∨ Ordered (H false) (H true)) :
    ¬ (H a false = false ∧ H a true = true ∧ H b false = true ∧ H b true = false) := by
  revert H a b
  unfold Ordered
  decide +kernel

#print axioms responseOrder

end ColumnPolarity
