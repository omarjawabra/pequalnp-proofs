import ColumnPolarity

namespace ColumnPolarity
open TightExpressions LinkedExpressions ColumnCases ReadOnceTables ResidualProgramTables
open PEqualNP.Represents

def input (label : Nat → Fin 7) (j : Fin 4) (i : Fin 5) : Env :=
  fun q => (raw (label q)).getLsbD (4*i.val+j.val)

def pin (j : Fin 4) (hj : j ≠ 3) : Fin 7 := ⟨4+j.val,by omega⟩

theorem bits : ∀ (v : Fin 7) (j : Fin 4) (i : Fin 5),
    (raw v).getLsbD (4*i.val+j.val) =
      decide (if v.val < 4 then v.val = i.val else v.val = 4+j.val) := by decide +kernel

theorem columnMove {label : Nat → Fin 7} {S : Multiset Nat}
    (inj : Set.InjOn label (S.toFinset : Set Nat)) (j : Fin 4) (hj : j ≠ 3)
    (all : S.toFinset.image label = Finset.univ) :
    ∃ p ∈ S, changes S p (input label 3) (input label j) := by
  obtain ⟨p,hp,e⟩ := Finset.mem_image.mp (all.symm ▸ Finset.mem_univ (pin j hj) :
    pin j hj ∈ S.toFinset.image label)
  refine ⟨p,Multiset.mem_toFinset.mp hp,?_⟩
  intro i q hq
  by_cases same : q = p
  · subst q
    simp [input,e,bits,pin]
  · have ne : label q ≠ pin j hj := fun h =>
      same (inj (Multiset.mem_toFinset.mpr hq) hp (h.trans e.symm))
    have val : (label q).val ≠ 4+j.val := fun h => ne (Fin.ext h)
    have top : (label q).val ≠ 4+(3 : Fin 4).val := by omega
    have eq : input label 3 i q = input label j i q := by
      simp only [input,bits,val,top]
    exact ⟨eq.le,fun _ => eq⟩

theorem rowOrColumn (label : Nat → Fin 7) (j : Fin 4) (i : Fin 5) (q : Nat) :
    input label j i q = (input label 3 i q || input label j 4 q) := by
  unfold input
  rw [bits,bits,bits]
  split
  · simp; omega
  · simp; omega

theorem firstOnly {w : Nat} {F : Expression} {B : Program} {p : Nat}
    (nd : (Program.bind w F B).free.Nodup) (part : p ∈ occurrences F)
    {x y : Env} (same : ∀ q ∈ (Program.bind w F B).free, q ≠ p → x q = y q)
    {a b : Bool} (ab : a = b) :
    B.eval (Function.update x w a) = B.eval (Function.update y w b) := by
  apply progAgrees
  intro q h
  by_cases eq : q = w
  · subst q; simp [ab]
  · rw [Function.update_of_ne eq,Function.update_of_ne eq]
    have mem : q ∈ B.free.filter (· ≠ w) := Multiset.mem_filter.mpr ⟨h,eq⟩
    apply same q (Multiset.mem_add.mpr (Or.inr mem))
    rintro rfl
    exact (Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2) part mem

/-- With a monotone first expression, any incomparable column whose
pin belongs to it already activates the expression on the implicit row. -/
theorem activate {w : Nat} {F : Expression} {B : Program} {p : Nat} {label : Nat → Fin 7}
    {j : Fin 4} (nd : (Program.bind w F B).free.Nodup) (sign : F.negations = 0)
    (inj : Set.InjOn label ((Program.bind w F B).free.toFinset : Set Nat))
    (part : p ∈ occurrences F)
    (vary : changes (Program.bind w F B).free p (input label 3) (input label j))
    (bad : ¬ chain (programTable (.bind w F B) label) j) :
    ∀ i, F.eval (input label j i) = true := by
  by_cases active : F.eval (input label j 4) = true
  · intro i
    apply Bool.le_antisymm (Bool.le_true _)
    rw [←active]
    apply mono F sign
    intro q _
    rw [rowOrColumn label j i q]
    exact Bool.le_iff_imp.mpr (by intro h; simp [h])
  have inactive := Bool.eq_false_iff.mpr active
  let H (b : Bool) := B.eval (Function.update (input label 3 4) w b)
  have transfer (i : Fin 5) :
      programTable (.bind w F B) label i 3 = programTable (.bind w F B) label i j ∨
      (programTable (.bind w F B) label i 3 = H false ∧
       programTable (.bind w F B) label i j = H true) := by
    by_cases hit : ∃ q ∈ occurrences F, input label 3 i q = true
    · obtain ⟨r,hr,high⟩ := hit
      have outside (q : Nat) (hq : q ∈ B.free) (ne : q ≠ w) : input label 3 i q = input label 3 4 q := by
        have neq : label r ≠ label q := by
          intro e
          have mem : q ∈ B.free.filter (· ≠ w) := Multiset.mem_filter.mpr ⟨hq,ne⟩
          have same := inj (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hr)))
            (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr mem))) e
          subst q
          exact (Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2) hr mem
        have val : (label r).val ≠ (label q).val := fun e => neq (Fin.ext e)
        simp only [input,bits,decide_eq_true_eq] at high ⊢
        split at high <;> split <;> simp <;> omega
      have lift (c : Fin 4) (h : ∀ q ∈ (Program.bind w F B).free, q ≠ p →
          input label 3 i q = input label c i q) :
          programTable (.bind w F B) label i c = H (F.eval (input label c i)) := by
        apply progAgrees B (x := Function.update (input label c i) w (F.eval (input label c i))) (y := Function.update (input label 3 4) w (F.eval (input label c i)))
        intro q hq
        by_cases eq : q = w
        · subst q; simp
        · rw [Function.update_of_ne eq,Function.update_of_ne eq]
          have mem : q ∈ B.free.filter (· ≠ w) := Multiset.mem_filter.mpr ⟨hq,eq⟩
          have qp : q ≠ p := by
            rintro rfl
            exact (Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2) part mem
          exact (h q (Multiset.mem_add.mpr (Or.inr mem)) qp).symm.trans (outside q hq eq)
      rw [lift 3 (by intros; rfl), lift j (fun q h => (vary i q h).2)]
      have inc : F.eval (input label 3 i) ≤ F.eval (input label j i) :=
        mono F sign (fun q h => (vary i q (Multiset.mem_add.mpr (Or.inl h))).1)
      revert inc
      generalize F.eval (input label 3 i) = a
      generalize F.eval (input label j i) = b
      cases a <;> cases b <;> simp
    · left
      apply firstOnly nd part (fun q h => (vary i q h).2)
      have eq (q : Nat) (hq : q ∈ occurrences F) : input label 3 i q = false :=
        Bool.eq_false_iff.mpr fun h => hit ⟨q,hq,h⟩
      have shift : F.eval (input label j i) = F.eval (input label j 4) := by
        apply agrees
        intro q hq
        rw [rowOrColumn label j i q,eq q hq,Bool.false_or]
      change F.eval (input label 3 i) = F.eval (input label j i)
      rw [shift,inactive]
      apply Bool.le_antisymm _ (Bool.false_le _)
      rw [←inactive]
      exact mono F sign fun q h => (eq q h).le.trans (Bool.false_le _)
  exfalso
  apply bad
  rcases le_total (H false) (H true) with le | ge
  · left; intro i
    rcases transfer i with eq | ⟨a,b⟩
    · exact eq.le
    · exact a.le.trans (le.trans b.ge)
  · right; intro i
    rcases transfer i with eq | ⟨a,b⟩
    · exact eq.ge
    · exact b.le.trans (ge.trans a.ge)

end ColumnPolarity
