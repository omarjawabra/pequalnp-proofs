import FirstBinding

namespace ColumnPolarity

open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables
open PEqualNP.Represents

def ready (P : Program) (label : Nat → Fin 7) : Prop :=
  P.free.Nodup ∧ P.negations ≤ 1 ∧ Set.InjOn label (P.free.toFinset : Set Nat) ∧
  P.free.toFinset.image label = Finset.univ ∧ distinctTable (programTable P label)

theorem twoChains {A : Grid}
    (one : ∀ a b : Fin 4, a ≠ 3 → b ≠ 3 → ¬ chain A a → ¬ chain A b → a = b) :
    structural A := by
  have enough (a b : Fin 4) (a3 : a ≠ 3) (b3 : b ≠ 3) (ne : a ≠ b)
      (ha : chain A a) (hb : chain A b) : structural A :=
    ⟨comparableOfChain A a a3 ha,fun e => exceptionSparse A e a b a3 b3 ne ha hb⟩
  by_cases h : chain A 0
  · by_cases k : chain A 1
    · exact enough 0 1 (by decide) (by decide) (by decide) h k
    · exact enough 0 2 (by decide) (by decide) (by decide) h
        (by by_contra n; exact (by decide : (1 : Fin 4) ≠ 2) (one _ _ (by decide) (by decide) k n))
  · exact enough 1 2 (by decide) (by decide) (by decide)
      (by by_contra n; exact (by decide : (0 : Fin 4) ≠ 1) (one _ _ (by decide) (by decide) h n))
      (by by_contra n; exact (by decide : (0 : Fin 4) ≠ 2) (one _ _ (by decide) (by decide) h n))

theorem plain (E : Expression) (label : Nat → Fin 7) (h : ready (.output E) label) :
    structural (programTable (.output E) label) := by
  obtain ⟨nd,_,inj,all,_⟩ := h
  apply twoChains
  intro a _ ne _ bad _
  obtain ⟨p,hp,vary⟩ := columnMove inj a ne all
  exact (bad (unate E p (Multiset.count_eq_one_of_mem nd hp).le vary)).elim

theorem firstUnique {w : Nat} {F : Expression} {B : Program} {label : Nat → Fin 7}
    (ok : ready (.bind w F B) label) (sign : F.negations = 0)
    {a b : Fin 4} {p q : Nat} (partP : p ∈ occurrences F) (partQ : q ∈ occurrences F)
    (va : changes (Program.bind w F B).free p (input label 3) (input label a))
    (vb : changes (Program.bind w F B).free q (input label 3) (input label b))
    (na : ¬ chain (programTable (.bind w F B) label) a)
    (nb : ¬ chain (programTable (.bind w F B) label) b) : a = b := by
  obtain ⟨nd,_,inj,_,diff⟩ := ok
  have x := activate nd sign inj partP va na
  have y := activate nd sign inj partQ vb nb
  by_contra ne
  obtain ⟨i,d⟩ := diff.2 a b ne
  apply d
  have eqA := firstOnly nd partP (x := input label 3 i) (y := input label a i)
    (fun r h => (va i r h).2) (x i).symm
  have eqB := firstOnly nd partQ (x := input label 3 i) (y := input label b i)
    (fun r h => (vb i r h).2) (y i).symm
  exact eqA.symm.trans eqB

theorem progMono (P : Program) (sign : P.negations = 0) {x y : Env}
    (inc : ∀ q ∈ P.free, x q ≤ y q) : P.eval x ≤ P.eval y := by
  induction P generalizing x y with
  | output e => exact mono e sign inc
  | bind w e body ih =>
    simp only [Program.negations,Nat.add_eq_zero_iff] at sign
    have ex := mono e sign.1 (x := x) (y := y) (fun q h => inc q (Multiset.mem_add.mpr (Or.inl h)))
    apply ih sign.2
    intro q h
    by_cases same : q = w
    · subst q
      simpa using ex
    · simpa only [Function.update_of_ne same] using
        inc q (Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨h,same⟩)))

theorem firstSign {w : Nat} {F : Expression} {B : Program} {label : Nat → Fin 7}
    (ok : ready (.bind w F B) label) {a : Fin 4} {p : Nat} (part : p ∈ occurrences F)
    (v : changes (Program.bind w F B).free p (input label 3) (input label a))
    (bad : ¬ chain (programTable (.bind w F B) label) a) : F.negations = 0 := by
  obtain ⟨nd,signs,_⟩ := ok
  by_contra neg
  rw [Program.negations] at signs
  have tail : B.negations = 0 := by omega
  have eq (i : Fin 5) := firstOnly nd part (x := input label 3 i) (y := input label a i)
    (fun q h => (v i q h).2) (rfl : F.eval (input label a i) = _)
  let H (i : Fin 5) (b : Bool) := B.eval (Function.update (input label 3 i) w b)
  have inc (i : Fin 5) (b c : Bool) (h : b ≤ c) : H i b ≤ H i c := by
    apply progMono B tail
    intro q _
    by_cases e : q = w <;> simp [e,h]
  have vary : changes (occurrences F) p (input label 3) (input label a) :=
    fun i q h => v i q (Multiset.mem_add.mpr (Or.inl h))
  have single := Multiset.count_eq_one_of_mem (Multiset.nodup_add.mp nd).1 part
  apply bad
  rcases unate F p single.le vary with le | ge
  · left; intro i; exact (inc i _ _ (le i)).trans (eq i).le
  · right; intro i; exact (eq i).ge.trans (inc i _ _ (ge i))

theorem tailChanges {w : Nat} {F : Expression} {B : Program} {label : Nat → Fin 7}
    {a : Fin 4} {p : Nat} (outside : p ∉ occurrences F)
    (v : changes (Program.bind w F B).free p (input label 3) (input label a)) :
    changes B.free p (fun i => Function.update (input label 3 i) w (F.eval (input label 3 i)))
      (fun i => Function.update (input label a i) w (F.eval (input label a i))) := by
  intro i q h
  by_cases same : q = w
  · have eq : F.eval (input label 3 i) = F.eval (input label a i) := by
      apply agrees
      intro r hr
      exact (v i r (Multiset.mem_add.mpr (Or.inl hr))).2 (by rintro rfl; contradiction)
    subst q; simp [eq]
  · simpa only [Function.update_of_ne same] using
      v i q (Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨h,same⟩)))

theorem tailSingle {w : Nat} {F : Expression} {B : Program} {p : Nat}
    (nd : (Program.bind w F B).free.Nodup) (hp : p ∈ (Program.bind w F B).free)
    (out : p ∉ occurrences F) : B.free.count p = 1 := by
  have h := (Multiset.mem_filter.mp ((Multiset.mem_add.mp hp).resolve_left out)).2
  have one := Multiset.count_eq_one_of_mem nd hp
  rw [Program.free,Multiset.count_add,Multiset.count_eq_zero.mpr out,filterCountAway _ _ h] at one
  exact (Nat.zero_add _).symm.trans one

theorem single (w : Nat) (F E : Expression) (label : Nat → Fin 7)
    (ok : ready (.bind w F (.output E)) label) :
    structural (programTable (.bind w F (.output E)) label) := by
  apply twoChains
  intro a b a3 b3 na nb
  obtain ⟨p,hp,va⟩ := columnMove ok.2.2.1 a a3 ok.2.2.2.1
  obtain ⟨q,hq,vb⟩ := columnMove ok.2.2.1 b b3 ok.2.2.2.1
  by_cases x : p ∈ occurrences F
  · by_cases y : q ∈ occurrences F
    · exact firstUnique ok (firstSign ok x va na) x y va vb na nb
    · exact (nb (unate E q (tailSingle ok.1 hq y).le (tailChanges y vb))).elim
  · exact (na (unate E p (tailSingle ok.1 hp x).le (tailChanges x va))).elim

#print axioms plain
#print axioms single

end ColumnPolarity
