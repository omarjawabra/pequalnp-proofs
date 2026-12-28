import NotCut

namespace Orbit
open ColumnCases ColumnPolarity ReadOnceTables

def rc (A : Grid) (i r : Fin 5) : Prop :=
  Ordered (fun j => A i j) (fun j => A r j)
def cc (A : Grid) (j c : Fin 4) : Prop :=
  Ordered (fun i => A i j) (fun i => A i c)

def core (A : Grid) (i r s : Fin 5) (j a b : Fin 4) : Prop :=
  A r j = A i a ∧ A r a = A i a ∧ A s j = A i b ∧ A s b = A i b ∧ A r b = A s a

def pattern (A : Grid) (i r : Fin 5) (j a b : Fin 4) : Prop :=
  A i a = true ∧ A i b = true ∧ A r b = false ∧
  ∃ d l, A i l = true ∧ A d l = false ∧ A d j = false ∧ A d a = true ∧ A d b = true ∧
    (l = j ∨ A i j = false)

instance (A : Grid) (i r : Fin 5) : Decidable (rc A i r) := by unfold rc Ordered; infer_instance
instance (A : Grid) (j c : Fin 4) : Decidable (cc A j c) := by unfold cc Ordered; infer_instance
instance (A : Grid) (i r s : Fin 5) (j a b : Fin 4) : Decidable (core A i r s j a b) := by
  unfold core; infer_instance
instance (A : Grid) (i r : Fin 5) (j a b : Fin 4) : Decidable (pattern A i r j a b) := by
  unfold pattern; infer_instance

abbrev target := table 898915

theorem rowPair : ∀ i, ∃ r s, r ≠ s ∧ ¬rc target i r ∧ ¬rc target i s := by decide +kernel
theorem colPair : ∀ j, ∃ a b, a ≠ b ∧ ¬cc target j a ∧ ¬cc target j b := by decide +kernel

set_option synthInstance.maxSize 3000 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 2000000 in
theorem test : ∀ i r s, r ≠ s → ¬rc target i r → ¬rc target i s →
    ∀ j a b, a ≠ b → ¬cc target j a → ¬cc target j b →
    (∀ t, ¬rc target i t → t = r ∨ t = s) → (∀ t, ¬cc target j t → t = a ∨ t = b) →
    core target i r s j a b → pattern target i r j a b := by decide +kernel

theorem moveRows {A : Grid} (e : exceptional A) :
    ∃ r s, r ≠ s ∧ ¬rc A 4 r ∧ ¬rc A 4 s := by
  obtain ⟨f,g,hf,hg,rfl⟩ := e
  obtain ⟨r,s,ne,hr,hs⟩ := rowPair (f 4)
  obtain ⟨a,rfl⟩ := hf r
  obtain ⟨b,rfl⟩ := hf s
  have pull (t : Fin 5) (h : rc (fun i j => target (f i) (g j)) 4 t) : rc target (f 4) (f t) := by
    rcases h with le | ge
    · left; intro j; obtain ⟨k,rfl⟩ := hg j; exact le k
    · right; intro j; obtain ⟨k,rfl⟩ := hg j; exact ge k
  exact ⟨a,b,fun eq => ne (congrArg f eq),fun h => hr (pull a h),fun h => hs (pull b h)⟩

theorem moveCols {A : Grid} (e : exceptional A) :
    ∃ a b, a ≠ b ∧ ¬cc A 3 a ∧ ¬cc A 3 b := by
  obtain ⟨f,g,hf,hg,rfl⟩ := e
  obtain ⟨a,b,ne,ha,hb⟩ := colPair (g 3)
  obtain ⟨r,rfl⟩ := hg a
  obtain ⟨s,rfl⟩ := hg b
  have pull (t : Fin 4) (h : cc (fun i j => target (f i) (g j)) 3 t) : cc target (g 3) (g t) := by
    rcases h with le | ge
    · left; intro j; obtain ⟨k,rfl⟩ := hf j; exact le k
    · right; intro j; obtain ⟨k,rfl⟩ := hf j; exact ge k
  exact ⟨r,s,fun eq => ne (congrArg g eq),fun h => ha (pull r h),fun h => hb (pull s h)⟩

theorem necessary {A : Grid} (e : exceptional A) {r s : Fin 5} {a b : Fin 4}
    (rs : r ≠ s) (nr : ¬rc A 4 r) (ns : ¬rc A 4 s)
    (ab : a ≠ b) (na : ¬cc A 3 a) (nb : ¬cc A 3 b)
    (rows : ∀ t, ¬rc A 4 t → t = r ∨ t = s) (cols : ∀ t, ¬cc A 3 t → t = a ∨ t = b)
    (h : core A 4 r s 3 a b) : pattern A 4 r 3 a b := by
  obtain ⟨f,g,hf,hg,rfl⟩ := e
  have fi := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf,rfl⟩).1
  have gi := ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg,rfl⟩).1
  have dr (t : Fin 5) (n : ¬rc (fun i j => target (f i) (g j)) 4 t) : ¬rc target (f 4) (f t) := by
    rintro (le | ge)
    · exact n (Or.inl fun j => le (g j))
    · exact n (Or.inr fun j => ge (g j))
  have dc (t : Fin 4) (n : ¬cc (fun i j => target (f i) (g j)) 3 t) : ¬cc target (g 3) (g t) := by
    rintro (le | ge)
    · exact n (Or.inl fun i => le (f i))
    · exact n (Or.inr fun i => ge (f i))
  have rr : ∀ t, ¬rc target (f 4) t → t = f r ∨ t = f s := by
    intro t n
    obtain ⟨k,rfl⟩ := hf t
    apply Or.imp (congrArg f) (congrArg f)
    apply rows k
    rintro (le | ge)
    · apply n; left; intro j; obtain ⟨l,rfl⟩ := hg j; exact le l
    · apply n; right; intro j; obtain ⟨l,rfl⟩ := hg j; exact ge l
  have co : ∀ t, ¬cc target (g 3) t → t = g a ∨ t = g b := by
    intro t n
    obtain ⟨k,rfl⟩ := hg t
    apply Or.imp (congrArg g) (congrArg g)
    apply cols k
    rintro (le | ge)
    · apply n; left; intro i; obtain ⟨l,rfl⟩ := hf i; exact le l
    · apply n; right; intro i; obtain ⟨l,rfl⟩ := hf i; exact ge l
  obtain ⟨x,y,z,d,l,h1,h2,h3,h4,h5,h6⟩ :=
    test _ _ _ (fi.ne rs) (dr r nr) (dr s ns) _ _ _ (gi.ne ab) (dc a na) (dc b nb) rr co h
  obtain ⟨t,rfl⟩ := hf d
  obtain ⟨k,rfl⟩ := hg l
  exact ⟨x,y,z,t,k,h1,h2,h3,h4,h5,h6.imp_left (fun eq => gi eq)⟩

#print axioms necessary
end Orbit
