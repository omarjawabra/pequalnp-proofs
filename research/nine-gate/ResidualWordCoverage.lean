import PackedProgram

namespace ResidualProgramTables

open PEqualNP.Represents LinkedExpressions

def programTable (P : Program) (label : Nat → Fin 7) (i : Fin 5) (j : Fin 4) : Bool :=
  P.eval (fun p => (ReadOnceTables.raw (label p)).getLsbD (4*i.val+j.val))

def ProgramCoverage : Prop :=
  ∀ (P : Program) (label : Nat → Fin 7),
    P.realBindings → P.free.Nodup → P.sharing ≤ 2 → P.negations ≤ 1 →
    (∀ i ∈ P.free, i < 10) → (∀ i ∈ P.names, 10 ≤ i) →
    Set.InjOn label (P.free.toFinset : Set Nat) →
    P.free.toFinset.image label = Finset.univ →
    ReadOnceTables.distinctTable (programTable P label) → RepSizeAtMost (programTable P label) 13

end ResidualProgramTables

namespace ResidualWordCoverage

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open TightExpressions LinkedExpressions OccurrenceDescriptors ProgramShapes

def rawAtoms (M : Multiset (Fin 9)) : Multiset (Fin 9) := M.filter (fun i => i.val < 7)

def rawDomain : Finset (Fin 9) := (Finset.univ : Finset (Fin 7)).image fun i => i.castAdd 2

def admitted (M : Multiset (Fin 9)) : Prop := M.card ≤ 9 ∧ (rawAtoms M).Nodup

theorem downward {S T : Multiset (Fin 9)} (small : S ≤ T) (good : admitted T) : admitted S :=
  ⟨(Multiset.card_le_card small).trans good.1,
    Multiset.nodup_of_le (Multiset.filter_le_filter _ small) good.2⟩

def exactInputs (M : Multiset (Fin 9)) : Prop := M.Nodup ∧ M.toFinset = rawDomain

def extracts (word : Nat) : Prop :=
  ReadOnceTables.distinctTable (ReadOnceTables.table word) → RepSizeAtMost (ReadOnceTables.table word) 13

def Verified (allowed : Multiset (Fin 9) → Nat → Finset (BitVec 80)) : Prop :=
  OccurrencePool.Closed PackedProgram.raw admitted allowed ∧
  (∀ U a, exactInputs (rawAtoms U) → U.count 7 = 0 → U.count 8 = 0 →
    a ≤ 1 → ∀ x ∈ allowed U a, extracts x.toNat) ∧
  (∀ U V a b, exactInputs (rawAtoms U + rawAtoms V) →
    U.count 7 = 0 → U.count 8 = 0 → V.count 8 = 0 → (V.count 7 = 2 ∨ V.count 7 = 3) →
    a+b ≤ 1 → ∀ x ∈ allowed U a, ∀ y ∈ allowed V b, extracts (PackedProgram.useOne x y)) ∧
  (∀ U V W a b c, exactInputs (rawAtoms U + rawAtoms V + rawAtoms W) →
    U.count 7 = 0 → U.count 8 = 0 → V.count 8 = 0 → V.count 7 + W.count 7 = 2 → W.count 8 = 2 →
    a+b+c ≤ 1 → ∀ x ∈ allowed U a, ∀ y ∈ allowed V b, ∀ z ∈ allowed W c,
      extracts (PackedProgram.useTwo x y z))

theorem exactMapped (P : Program) (label : Nat → Fin 7)
    (unique : P.free.Nodup) (injection : Set.InjOn label (P.free.toFinset : Set Nat))
    (all : P.free.toFinset.image label = Finset.univ) :
    exactInputs (P.free.map (fun p => (label p).castAdd 2)) := by
  constructor
  · apply Multiset.Nodup.map_on _ unique
    intro i hi j hj eq
    apply injection (Multiset.mem_toFinset.mpr hi) (Multiset.mem_toFinset.mpr hj)
    exact Fin.ext (congrArg (fun x : Fin 9 => x.val) eq)
  · rw [Multiset.toFinset_map,show (fun p => (label p).castAdd 2) = (fun x => x.castAdd 2) ∘ label from rfl,
      ←Finset.image_image,all]
    rfl

theorem nonempty (E : Expression) : 0 < (occurrences E).card := by
  induction E with
  | input p => simp [occurrences]
  | binary join p q hp hq => simp [occurrences]; omega
  | inverse E ih => exact ih

theorem zeroTags (E : Expression) (label : Nat → Fin 7) :
    (usage E label none none).count 7 = 0 ∧ (usage E label none none).count 8 = 0 := by
  simp [leftCount,rightCount]

theorem coverage {allowed : Multiset (Fin 9) → Nat → Finset (BitVec 80)}
    (verified : Verified allowed) : ResidualProgramTables.ProgramCoverage := by
  intro P label real unique sharing signs raw bound injection all
  have codes := exactMapped P label unique injection all
  have supportSize : P.free.card = 7 := by
    have card := congrArg Finset.card (show
        (P.free.map (fun p => (label p).castAdd 2)).toFinset = rawDomain from codes.2)
    rw [Multiset.toFinset_card_of_nodup codes.1,Multiset.card_map] at card
    have size : rawDomain.card = 7 := by decide +kernel
    omega
  have leaves := ProgramWord.leavesBound P real sharing supportSize.le
  rcases ProgramShapes.classify P real sharing with ⟨E,rfl⟩ |
    ⟨u,F,E,rfl,tagCount⟩ | ⟨u,v,F,G,E,rfl,second,_,first⟩
  · let U := usage E label none none
    have input : exactInputs (rawAtoms U) := by
      simpa only [U,rawAtoms,rawUsage,ProgramScopes.plainInputs,Program.free] using codes
    have sizeU : U.card ≤ 9 := by
      change (occurrences E).card = 7 at supportSize
      simpa [U,usage,Multiset.card_map] using (show (occurrences E).card ≤ 9 by omega)
    have word := OccurrencePool.wordAllowed verified.1 downward E (PackedProgram.named label none none)
      (show admitted U from ⟨sizeU,input.1⟩) signs
    have boundWord := verified.2.1 U E.negations input (zeroTags E label).1 (zeroTags E label).2 signs _ word
    have eq : ReadOnceTables.table (PackedProgram.packed E label none none).toNat =
        ResidualProgramTables.programTable (.output E) label := by
      funext i j
      let k : Fin 20 := ⟨4*i.val+j.val,by omega⟩
      have value := PackedProgram.atBit E label none none false false k
      simpa [PackedProgram.column,BitVec.getLsbD,ReadOnceTables.table,ResidualProgramTables.programTable,
        Program.eval,k] using value
    rw [←eq]
    exact boundWord
  · let U := usage F label none none
    let V := usage E label (some u) none
    have input : exactInputs (rawAtoms U + rawAtoms V) := by
      simpa only [U,V,rawAtoms,rawUsage,ProgramScopes.plainInputs,ProgramScopes.oneFree,Multiset.map_add] using codes
    have rawU := (Multiset.nodup_add.mp input.1).1
    have rawV := (Multiset.nodup_add.mp input.1).2.1
    have countV : V.count 7 = (occurrences E).count u := by
      unfold V
      rw [leftCount,Multiset.count_eq_card_filter_eq]
      simp
    have unused : V.count 8 = 0 := by simp [V,rightCount]
    dsimp [Program.negations] at signs
    have formulaSize : (occurrences F).card + (occurrences E).card ≤ 9+1 := by
      have balance := ProgramWord.leafBalance (Program.bind u F (.output E)) real
      change (occurrences F).card+(occurrences E).card =
        (Program.bind u F (.output E)).free.card+(0+((occurrences E).count u-1))+1 at balance
      change (Program.bind u F (.output E)).free.card = 7 at supportSize
      omega
    have sizeU : U.card ≤ 9 := by simpa [U,usage] using (show (occurrences F).card ≤ 9 by have h := nonempty E; omega)
    have sizeV : V.card ≤ 9 := by simpa [V,usage] using (show (occurrences E).card ≤ 9 by have h := nonempty F; omega)
    have left := OccurrencePool.wordAllowed verified.1 downward F (PackedProgram.named label none none)
      (show admitted U from ⟨sizeU,rawU⟩) (by omega)
    have body := OccurrencePool.wordAllowed verified.1 downward E (PackedProgram.named label (some u) none)
      (show admitted V from ⟨sizeV,rawV⟩) (by omega)
    have boundWord := verified.2.2.1 U V F.negations E.negations input (zeroTags F label).1
      (zeroTags F label).2 unused (by rwa [countV]) signs _ left _ body
    have eq : ReadOnceTables.table (PackedProgram.useOne (PackedProgram.packed F label none none)
        (PackedProgram.packed E label (some u) none)) = ResidualProgramTables.programTable (.bind u F (.output E)) label := by
      funext i j
      exact PackedProgram.one u F E label ⟨4*i.val+j.val,by omega⟩
    rw [←eq]
    exact boundWord
  · let U := usage F label none none
    let V := usage G label (some u) none
    let W := usage E label (some u) (some v)
    have input : exactInputs (rawAtoms U + rawAtoms V + rawAtoms W) := by
      simpa only [U,V,W,rawAtoms,rawUsage,ProgramScopes.plainInputs,ProgramScopes.twoFree,Multiset.map_add] using codes
    have both := Multiset.nodup_add.mp input.1
    have rawU := (Multiset.nodup_add.mp both.1).1
    have rawV := (Multiset.nodup_add.mp both.1).2.1
    have rawW := both.2.1
    have leftV : V.count 7 = (occurrences G).count u := by
      unfold V
      rw [leftCount,Multiset.count_eq_card_filter_eq]
      simp
    have rightV : V.count 8 = 0 := by simp [V,rightCount]
    have rightW : W.count 8 = 2 := by
      unfold W
      rw [←second,rightCount,Multiset.count_eq_card_filter_eq]
      simp
    have tags : V.count 7 + W.count 7 = 2 := by
      unfold W
      rw [leftV,leftCount]
      by_cases same : u = v
      · subst v
        simp at first
        simp [first]
      · have strip : ((occurrences E).filter fun i => some u = some i ∧ some v ≠ some i).card =
            (occurrences E).count u := by
          rw [Multiset.count_eq_card_filter_eq]
          apply congrArg Multiset.card
          apply Multiset.filter_congr
          intro i _
          simp only [Option.some.injEq]
          constructor
          · exact And.left
          · intro eq
            subst i
            exact ⟨rfl,fun h => same (Option.some.inj h).symm⟩
        rw [strip]
        simp only [ite_eq_right same] at first
        omega
    dsimp [Program.negations] at signs
    have total : (occurrences F).card+(occurrences G).card+(occurrences E).card ≤ 11 := by
      simpa only [ProgramWord.leaves,Nat.add_assoc] using leaves
    have sizeU : U.card ≤ 9 := by
      simpa [U,usage] using (show (occurrences F).card ≤ 9 by have f := nonempty G; have e := nonempty E; omega)
    have sizeV : V.card ≤ 9 := by
      simpa [V,usage] using (show (occurrences G).card ≤ 9 by have f := nonempty F; have e := nonempty E; omega)
    have sizeW : W.card ≤ 9 := by
      simpa [W,usage] using (show (occurrences E).card ≤ 9 by have f := nonempty F; have e := nonempty G; omega)
    have part := OccurrencePool.wordAllowed verified.1 downward F (PackedProgram.named label none none)
      (show admitted U from ⟨sizeU,rawU⟩) (by omega)
    have other := OccurrencePool.wordAllowed verified.1 downward G (PackedProgram.named label (some u) none)
      (show admitted V from ⟨sizeV,rawV⟩) (by omega)
    have body := OccurrencePool.wordAllowed verified.1 downward E (PackedProgram.named label (some u) (some v))
      (show admitted W from ⟨sizeW,rawW⟩) (by omega)
    have boundWord := verified.2.2.2 U V W F.negations G.negations E.negations input (zeroTags F label).1
      (zeroTags F label).2 rightV tags rightW (by omega) _ part _ other _ body
    have eq : ReadOnceTables.table (PackedProgram.useTwo (PackedProgram.packed F label none none)
        (PackedProgram.packed G label (some u) none) (PackedProgram.packed E label (some u) (some v))) =
        ResidualProgramTables.programTable (.bind u F (.bind v G (.output E))) label := by
      funext i j
      exact PackedProgram.two u v F G E label ⟨4*i.val+j.val,by omega⟩
    rw [←eq]
    exact boundWord

#print axioms coverage

end ResidualWordCoverage
