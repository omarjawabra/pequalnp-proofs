import ComparablePrograms

/-! Row version of first and second activation, with the two finite axes exchanged. -/
namespace RowPolarity

open TightExpressions LinkedExpressions ColumnCases ReadOnceTables
open ColumnPolarity (Env changes Ordered agrees mono progAgrees unate firstOnly
  ready restOnly response responseOrder noReversal two tail Context)

def input (label : Nat → Fin 7) (j : Fin 5) (i : Fin 4) : Env :=
  ColumnPolarity.input label i j

def programTable (P : Program) (label : Nat → Fin 7) (i : Fin 4) (j : Fin 5) :=
  ResidualProgramTables.programTable P label j i

def chain (A : Fin 4 → Fin 5 → Bool) (j : Fin 5) : Prop :=
  Ordered (fun i => A i 4) (fun i => A i j)

def pin (j : Fin 5) (_ : j ≠ 4) : Fin 7 := ⟨j.val,by omega⟩

theorem bits : ∀ (v : Fin 7) (j : Fin 5) (i : Fin 4),
    (raw v).getLsbD (4*j.val+i.val) =
      decide (if v.val < 4 then v.val = j.val else v.val = 4+i.val) := by decide +kernel

theorem rowMove {label : Nat → Fin 7} {S : Multiset Nat}
    (inj : Set.InjOn label (S.toFinset : Set Nat)) (j : Fin 5) (hj : j ≠ 4)
    (all : S.toFinset.image label = Finset.univ) :
    ∃ p ∈ S, changes S p (input label 4) (input label j) := by
  obtain ⟨p,hp,e⟩ := Finset.mem_image.mp (all.symm ▸ Finset.mem_univ (pin j hj) :
    pin j hj ∈ S.toFinset.image label)
  refine ⟨p,Multiset.mem_toFinset.mp hp,?_⟩
  intro i q hq
  by_cases same : q = p
  · subst q
    have low : j.val < 4 := by omega
    simp [input,ColumnPolarity.input,e,bits,pin,low]
  · have ne : label q ≠ pin j hj := fun h =>
      same (inj (Multiset.mem_toFinset.mpr hq) hp (h.trans e.symm))
    have val : (label q).val ≠ j.val := fun h => ne (Fin.ext h)
    have eq : input label 4 i q = input label j i q := by
      simp only [input,ColumnPolarity.input,bits]
      split <;> simp; omega
    exact ⟨eq.le,fun _ => eq⟩

theorem rowOrColumn (label : Nat → Fin 7) (j : Fin 5) (i : Fin 4) (q : Nat) :
    input label j i q = (input label 4 i q || input label j 3 q) := by
  unfold input ColumnPolarity.input
  rw [bits,bits,bits]
  split
  · simp; omega
  · simp; omega

/-- With a monotone first expression, any incomparable row whose
pin belongs to it already activates the expression on the implicit column. -/
theorem activate {w : Nat} {F : Expression} {B : Program} {p : Nat} {label : Nat → Fin 7}
    {j : Fin 5} (nd : (Program.bind w F B).free.Nodup) (sign : F.negations = 0)
    (inj : Set.InjOn label ((Program.bind w F B).free.toFinset : Set Nat))
    (part : p ∈ occurrences F)
    (vary : changes (Program.bind w F B).free p (input label 4) (input label j))
    (bad : ¬ chain (programTable (.bind w F B) label) j) :
    ∀ i, F.eval (input label j i) = true := by
  by_cases active : F.eval (input label j 3) = true
  · intro i
    apply Bool.le_antisymm (Bool.le_true _)
    rw [←active]
    apply mono F sign
    intro q _
    rw [rowOrColumn label j i q]
    exact Bool.le_iff_imp.mpr (by intro h; simp [h])
  have inactive := Bool.eq_false_iff.mpr active
  let H (b : Bool) := B.eval (Function.update (input label 4 3) w b)
  have transfer (i : Fin 4) :
      programTable (.bind w F B) label i 4 = programTable (.bind w F B) label i j ∨
      (programTable (.bind w F B) label i 4 = H false ∧
       programTable (.bind w F B) label i j = H true) := by
    by_cases hit : ∃ q ∈ occurrences F, input label 4 i q = true
    · obtain ⟨r,hr,high⟩ := hit
      have outside (q : Nat) (hq : q ∈ B.free) (ne : q ≠ w) : input label 4 i q = input label 4 3 q := by
        have neq : label r ≠ label q := by
          intro e
          have mem : q ∈ B.free.filter (· ≠ w) := Multiset.mem_filter.mpr ⟨hq,ne⟩
          have same := inj (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hr)))
            (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr mem))) e
          subst q
          exact (Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2) hr mem
        have val : (label r).val ≠ (label q).val := fun e => neq (Fin.ext e)
        simp only [input,ColumnPolarity.input,bits,decide_eq_true_eq] at high ⊢
        split at high <;> split <;> simp <;> omega
      have lift (c : Fin 5) (h : ∀ q ∈ (Program.bind w F B).free, q ≠ p →
          input label 4 i q = input label c i q) :
          programTable (.bind w F B) label i c = H (F.eval (input label c i)) := by
        apply progAgrees B (x := Function.update (input label c i) w (F.eval (input label c i))) (y := Function.update (input label 4 3) w (F.eval (input label c i)))
        intro q hq
        by_cases eq : q = w
        · subst q; simp
        · rw [Function.update_of_ne eq,Function.update_of_ne eq]
          have mem : q ∈ B.free.filter (· ≠ w) := Multiset.mem_filter.mpr ⟨hq,eq⟩
          have qp : q ≠ p := by
            rintro rfl
            exact (Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2) part mem
          exact (h q (Multiset.mem_add.mpr (Or.inr mem)) qp).symm.trans (outside q hq eq)
      rw [lift 4 (by intros; rfl), lift j (fun q h => (vary i q h).2)]
      have inc : F.eval (input label 4 i) ≤ F.eval (input label j i) :=
        mono F sign (fun q h => (vary i q (Multiset.mem_add.mpr (Or.inl h))).1)
      revert inc
      generalize F.eval (input label 4 i) = a
      generalize F.eval (input label j i) = b
      cases a <;> cases b <;> simp
    · left
      apply firstOnly nd part (fun q h => (vary i q h).2)
      have eq (q : Nat) (hq : q ∈ occurrences F) : input label 4 i q = false :=
        Bool.eq_false_iff.mpr fun h => hit ⟨q,hq,h⟩
      have shift : F.eval (input label j i) = F.eval (input label j 3) := by
        apply agrees
        intro q hq
        rw [rowOrColumn label j i q,eq q hq,Bool.false_or]
      change F.eval (input label 4 i) = F.eval (input label j i)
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

abbrev state (u : Nat) (F : Expression) (label : Nat → Fin 7) (j : Fin 5) (i : Fin 4) :=
  Function.update (input label j i) u (F.eval (input label j i))

theorem tailChanges {w : Nat} {F : Expression} {B : Program} {label : Nat → Fin 7}
    {a : Fin 5} {p : Nat} (outside : p ∉ occurrences F)
    (v : changes (Program.bind w F B).free p (input label 4) (input label a)) :
    changes B.free p (fun i => Function.update (input label 4 i) w (F.eval (input label 4 i)))
      (fun i => Function.update (input label a i) w (F.eval (input label a i))) := by
  intro i q h
  by_cases same : q = w
  · have eq : F.eval (input label 4 i) = F.eval (input label a i) := by
      apply agrees
      intro r hr
      exact (v i r (Multiset.mem_add.mpr (Or.inl hr))).2 (by rintro rfl; contradiction)
    subst q; simp [eq]
  · simpa only [Function.update_of_ne same] using
      v i q (Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨h,same⟩)))

variable {u v : Nat} {F G E : Expression} {label : Nat → Fin 7}
variable {p : Nat} {j : Fin 5}

structure Later (u v : Nat) (F G E : Expression) (label : Nat → Fin 7) (j : Fin 5) (p : Nat)
    extends Context u v F G E label where
  hp : p ∈ (two u v F G E).free
  outside : p ∉ occurrences F
  move : changes (two u v F G E).free p (input label 4) (input label j)
  bad : ¬ chain (programTable (two u v F G E) label) j

namespace Later

theorem once (d : Later u v F G E label j p) : (tail v G E).free.count p = 1 :=
  ColumnPolarity.tailSingle d.ok.1 d.hp d.outside

theorem vary (d : Later u v F G E label j p) :
    changes (tail v G E).free p (state u F label 4) (state u F label j) :=
  tailChanges d.outside d.move

theorem part (d : Later u v F G E label j p) : p ∈ occurrences G :=
  ColumnPolarity.lastUnate d.once d.vary d.bad

theorem signs (d : Later u v F G E label j p) :
    F.negations = 0 ∧ G.negations = 0 ∧ E.negations = 1 := by
  have cap := d.ok.2.1
  simp only [Program.negations] at cap
  have h := ColumnPolarity.restSign d.once d.part d.vary d.bad (by omega)
  exact ⟨by omega,h⟩

theorem sameFirst (d : Later u v F G E label j p) (i : Fin 4) :
    F.eval (input label j i) = F.eval (input label 4 i) := by
  apply agrees
  intro q h
  exact ((d.move i q (Multiset.mem_add.mpr (Or.inl h))).2
    (by rintro rfl; exact d.outside h)).symm

theorem rowHigh {i : Fin 4} {r : Nat} (hr : input label 4 i r = true) :
    (label r).val = 4 + i.val := by
  simp only [input,ColumnPolarity.input,bits,decide_eq_true_eq] at hr
  split at hr <;> omega

theorem lowAtEmpty (label : Nat → Fin 7) (q : Nat) : input label 4 3 q = false := by
  simp only [input,ColumnPolarity.input,bits,decide_eq_false_iff_not]
  split <;> omega

/-- If the second component changes while the chosen row is inactive at
the implicit column, its column signal comes from the first or second component. -/
theorem hit (d : Later u v F G E label j p) (i : Fin 4)
    (off : G.eval (state u F label j 3) = false)
    (diff : programTable (two u v F G E) label i 4 ≠ programTable (two u v F G E) label i j) :
    ∃ r, (r ∈ occurrences F ∨ (r ∈ occurrences G ∧ r ≠ u)) ∧ input label 4 i r = true := by
  by_contra none
  have first : F.eval (input label 4 i) = F.eval (input label 4 3) := by
    apply agrees
    intro r h
    rw [lowAtEmpty]
    exact Bool.eq_false_iff.mpr (fun a => none ⟨r,Or.inl h,a⟩)
  have shift : G.eval (state u F label j i) = G.eval (state u F label j 3) := by
    apply agrees
    intro r h
    by_cases eq : r = u
    · subst r
      simp only [state,Function.update_self,d.sameFirst,first]
    · have low := Bool.eq_false_iff.mpr (fun a => none ⟨r,Or.inr ⟨h,eq⟩,a⟩)
      simp only [state,Function.update_of_ne eq]
      rw [rowOrColumn label j i r,low,Bool.false_or]
  apply diff
  apply restOnly d.once d.part (x := state u F label 4 i) (y := state u F label j i)
    (fun q h => (d.vary i q h).2)
  apply Bool.le_antisymm (mono G d.signs.2.1
    (fun q h => (d.vary i q (Multiset.mem_add.mpr (Or.inl h))).1))
  rw [shift,off]
  exact Bool.false_le _

theorem hidden (d : Later u v F G E label j p) (i : Fin 4)
    (hit : ∃ r, (r ∈ occurrences F ∨ (r ∈ occurrences G ∧ r ≠ u)) ∧ input label 4 i r = true)
    (q : Nat) (hq : q ∈ occurrences E) (qu : q ≠ u) (qv : q ≠ v) : input label 4 i q = false := by
  obtain ⟨r,hr,high⟩ := hit
  have qm : q ∈ (occurrences E).filter (· ≠ v) := Multiset.mem_filter.mpr ⟨hq,qv⟩
  have m : q ∈ (tail v G E).free.filter (· ≠ u) :=
    Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inr qm),qu⟩
  have free : q ∈ (two u v F G E).free := Multiset.mem_add.mpr (Or.inr m)
  have rf : r ∈ (two u v F G E).free := by
    rcases hr with h | ⟨h,e⟩
    · exact Multiset.mem_add.mpr (Or.inl h)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inl h),e⟩))
  apply Bool.eq_false_iff.mpr
  intro h
  have same := d.ok.2.2.1 (Multiset.mem_toFinset.mpr rf) (Multiset.mem_toFinset.mpr free)
    (Fin.ext ((rowHigh high).trans (rowHigh h).symm))
  subst r
  have nd := Multiset.nodup_add.mp d.ok.1
  have out : q ∉ occurrences F := fun h => Multiset.disjoint_left.mp nd.2.2 h m
  have single := ColumnPolarity.tailSingle d.ok.1 free out
  have g := Multiset.count_pos.mpr ((hr.resolve_left out).1)
  have e := Multiset.count_pos.mpr qm
  simp only [Program.free,Multiset.count_add] at single
  omega

theorem zero (F : Expression) (sign : F.negations = 0) (label : Nat → Fin 7) :
    F.eval (input label 4 3) = false := by
  induction F with
  | input q => exact lowAtEmpty label q
  | inverse e _ => simp [Expression.negations] at sign
  | binary op l r hl hr =>
    simp only [Expression.negations,Nat.add_eq_zero_iff] at sign
    simp [Expression.eval,hl sign.1,hr sign.2]

theorem forced (d : Later u v F G E label j p) (i : Fin 4)
    (off : G.eval (state u F label j 3) = false)
    (diff : programTable (two u v F G E) label i 4 ≠ programTable (two u v F G E) label i j) :
    let a := F.eval (input label 4 i)
    programTable (two u v F G E) label i 4 = response u v E a false ∧
    programTable (two u v F G E) label i j = response u v E a true ∧
    (a = false ∨ u ∈ occurrences G) := by
  have hit := d.hit i off diff
  have evaluation (b : Bool) :
      E.eval (Function.update (state u F label 4 i) v b) =
      response u v E (F.eval (input label 4 i)) b := by
    apply agrees
    intro q hq
    by_cases qv : q = v
    · subst q; simp
    · by_cases qu : q = u
      · subst q; simp [state,qv]
      · simp only [state,Function.update_of_ne qv,Function.update_of_ne qu]
        exact d.hidden i hit q hq qu qv
  have left : programTable (two u v F G E) label i 4 =
      response u v E (F.eval (input label 4 i)) (G.eval (state u F label 4 i)) :=
    evaluation _
  have right : programTable (two u v F G E) label i j =
      response u v E (F.eval (input label 4 i)) (G.eval (state u F label j i)) := by
    refine Eq.trans ?_ (evaluation _)
    exact (restOnly d.once d.part (x := state u F label 4 i) (y := state u F label j i)
      (fun q h => (d.vary i q h).2) (rfl : G.eval (state u F label j i) = _)).symm
  have ne : G.eval (state u F label 4 i) ≠ G.eval (state u F label j i) := by
    intro eq
    exact diff (left.trans (by rw [eq,←right]))
  have le := mono G d.signs.2.1 (x := state u F label 4 i) (y := state u F label j i)
    (fun q h => (d.vary i q (Multiset.mem_add.mpr (Or.inl h))).1)
  have strict : G.eval (state u F label 4 i) = false ∧ G.eval (state u F label j i) = true := by
    revert ne le
    generalize G.eval (state u F label 4 i) = x
    generalize G.eval (state u F label j i) = y
    cases x <;> cases y <;> decide
  rw [strict.1] at left
  rw [strict.2] at right
  refine ⟨left,right,?_⟩
  by_cases h : u ∈ occurrences G
  · exact Or.inr h
  left
  rw [←zero F d.signs.1 label]
  apply agrees
  intro q hq
  rw [lowAtEmpty]
  apply Bool.eq_false_iff.mpr
  intro hi
  have same : G.eval (state u F label j i) = G.eval (state u F label j 3) := by
    apply agrees
    intro r hr
    have ru : r ≠ u := by rintro rfl; contradiction
    simp only [state,Function.update_of_ne ru]
    have low : input label 4 i r = false := by
      apply Bool.eq_false_iff.mpr
      intro high
      have mem : r ∈ (tail v G E).free.filter (· ≠ u) :=
        Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inl hr),ru⟩
      have a : q ∈ (two u v F G E).free := Multiset.mem_add.mpr (Or.inl hq)
      have b : r ∈ (two u v F G E).free := Multiset.mem_add.mpr (Or.inr mem)
      have eq := d.ok.2.2.1 (Multiset.mem_toFinset.mpr a) (Multiset.mem_toFinset.mpr b)
        (Fin.ext ((rowHigh hi).trans (rowHigh high).symm))
      subst r
      exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp d.ok.1).2.2 hq mem
    rw [rowOrColumn label j i r, low,Bool.false_or]
  exact Bool.noConfusion (strict.2.symm.trans (same.trans off))

theorem active (d : Later u v F G E label j p) (i : Fin 4) :
    G.eval (state u F label j i) = true := by
  have base : G.eval (state u F label j 3) = true := by
    by_contra h
    have off := Bool.eq_false_iff.mpr h
    have bad := d.bad
    unfold chain Ordered at bad
    rw [not_or] at bad
    replace bad := And.intro (not_forall.mp bad.1) (not_forall.mp bad.2)
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := bad
    have neA : programTable (two u v F G E) label a 4 ≠ programTable (two u v F G E) label a j :=
      fun e => ha (le_of_eq e)
    have neB : programTable (two u v F G E) label b 4 ≠ programTable (two u v F G E) label b j :=
      fun e => hb (le_of_eq e.symm)
    obtain ⟨al,ar,ax⟩ := d.forced a off neA
    obtain ⟨bl,br,bx⟩ := d.forced b off neB
    have rel : F.eval (input label 4 b) = F.eval (input label 4 a) ∨
        Ordered (response u v E false) (response u v E true) := by
      by_cases used : u ∈ occurrences G
      · exact Or.inr (responseOrder d.live d.budget used)
      · exact Or.inl ((bx.resolve_right used).trans (ax.resolve_right used).symm)
    apply noReversal _ _ _ rel
    rw [←bl,←br,←al,←ar]
    have pair : ∀ a b : Bool, ¬ a ≤ b → a = true ∧ b = false := by decide
    exact ⟨(pair _ _ hb).2,(pair _ _ hb).1,pair _ _ ha⟩
  apply Bool.le_antisymm (Bool.le_true _)
  rw [←base]
  apply mono G d.signs.2.1
  intro q _
  by_cases same : q = u
  · subst q
    simp only [state,Function.update_self,d.sameFirst,zero F d.signs.1,Bool.false_le]
  · simp only [state,Function.update_of_ne same]
    rw [rowOrColumn label j i q]
    exact Bool.le_iff_imp.mpr (by intro h; simp [h])

#print axioms active

end Later
end RowPolarity
