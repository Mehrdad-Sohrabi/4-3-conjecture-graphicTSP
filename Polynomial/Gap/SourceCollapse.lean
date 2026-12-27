import Gap.SourceCriterion

/-!
# Two outgoing sites and a connected interior (Section 11)

For the order only, identify the two exits. Every shore avoiding
both exits has at least two boundary edges. A cut vertex away from the
identified sink would have to carry four incidences. Removing the sink
leaves precisely the interior, which is connected by hypothesis.
-/
noncomputable section
namespace Gap.Source
open Finset Slots Shore
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p a c r : V}

def Inner (p a i : V) := i ≠ p ∧ i ≠ a

/-- Connectivity after removing both outgoing sites. -/
def Interior (G : SimpleGraph V) (p a : V) :=
  ∀ P : V → Prop, (∀ i j, Inner p a i → Inner p a j → G.Adj i j → (P i ↔ P j)) →
    ∀ i j, Inner p a i → Inner p a j → (P i ↔ P j)

/-- Only edges incident with the interior are used. In particular,
a direct edge between p and a can be left unused. -/
structure Region (G : SimpleGraph V) (p a : V) : Prop where
  distinct : p ≠ a
  cubic : Subcubic G
  inside : Interior G p a
  left : ∃ i, Inner p a i ∧ G.Adj p i
  right : ∃ i, Inner p a i ∧ G.Adj a i
  cuts : ∀ S : Finset V, S.Nonempty → p ∉ S → a ∉ S → 2 ≤ d G S

namespace Region
variable (h : Region G p a)
include h

theorem constant (P : V → Prop)
    (hc : ∀ i j, (Inner p a i ∨ Inner p a j) → G.Adj i j → (P i ↔ P j)) (i j : V) :
    P i ↔ P j := by
  obtain ⟨x,hx,he⟩ := h.left
  obtain ⟨y,hy,hf⟩ := h.right
  have ht := h.inside P (fun i j hi _ => hc i j (.inl hi))
  have one (i : V) : P i ↔ P x := by
    by_cases hi : i = p
    · subst i; exact hc _ _ (.inr hx) he
    by_cases hj : i = a
    · subst i; exact (hc _ _ (.inr hy) hf).trans (ht _ _ hy hx)
    exact ht i x ⟨hi,hj⟩ hx
  exact (one i).trans (one j).symm

theorem avoid (hr : Inner p a r) (P : V → Prop) (hp : P p ↔ P a)
    (hc : ∀ i j, i ≠ r → j ≠ r → G.Adj i j → (P i ↔ P j))
    (x y : V) (hx : x ≠ r) (hy : y ≠ r) : P x ↔ P y := by
  suffices one : ∀ i, i ≠ r → (P i ↔ P p) from (one _ hx).trans (one _ hy).symm
  intro i hi
  by_contra hn
  let S := univ.filter fun j => j ≠ r ∧ ¬ (P j ↔ P p)
  have mem (j : V) : j ∈ S ↔ j ≠ r ∧ ¬ (P j ↔ P p) := by simp [S]
  have hs : S.Nonempty := ⟨i,(mem i).mpr ⟨hi,hn⟩⟩
  have hp' : p ∉ S := by simp [mem]
  have ha' : a ∉ S := by simp [mem,hp.symm]
  have hr' : r ∉ S := by simp [mem]
  have he : d G S = flow G S {r} := by
    unfold d cut flow
    apply sum_congr rfl
    intro u hu
    rw [sum_singleton,sum_eq_single_of_mem r (mem_compl.mpr hr')]
    intro v hv hvr
    apply ite_eq_right
    intro huv
    exact mem_compl.mp hv ((mem v).mpr ⟨hvr,fun h' => ((mem _).mp hu).2
      ((hc u v ((mem _).mp hu).1 hvr huv).trans h')⟩)
  have H := h.cuts S hs hp' ha'
  have H' := h.cuts (S ∪ {r}) (hs.mono subset_union_left)
    (by simp [hp',hr.1.symm]) (by simp [ha',hr.2.symm])
  have ht := partition G (show Disjoint S {r} by simpa)
  have hl : (neigh G r).card ≤ 3 := h.cubic _
  rw [Shore.singleton] at ht
  omega

end Region

abbrev Collapsed (p a : V) := Option {i // Inner p a i}

def q (p a : V) (i : V) : Collapsed p a := if h : Inner p a i then some ⟨i,h⟩ else none

omit [Fintype V] [DecidableEq V] in
@[simp] theorem q_none {i : V} : q p a i = none ↔ ¬ Inner p a i := by
  unfold q
  split <;> simp_all

omit [Fintype V] [DecidableEq V] in
theorem q_ne {i : V} (hi : Inner p a i) : q p a i ≠ none := by simpa

omit [Fintype V] [DecidableEq V] in
theorem q_unique {i j : V} (hi : Inner p a i) (he : q p a i = q p a j) : i = j := by
  unfold q at he
  split_ifs at he; grind

omit [Fintype V] [DecidableEq V] in
theorem onto (p a : V) : Function.Surjective (q p a) := by
  rintro (_|⟨i,hi⟩)
  · exact ⟨p,by simp [q,Inner]; rfl⟩
  exact ⟨i,by simp [q,hi]⟩

def contracted (G : SimpleGraph V) (p a : V) : SimpleGraph (Collapsed p a) where
  Adj i j := i ≠ j ∧ ∃ x y, G.Adj x y ∧ q p a x = i ∧ q p a y = j
  symm := ⟨fun _ _ ⟨hn,x,y,he,hx,hy⟩ => ⟨hn.symm,y,x,he.symm,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace Region
variable (h : Region G p a)
include h

theorem quotient : TwoConnected (contracted G p a) := by
  intro z S hz hs ho
  by_contra! hno
  let P := fun i => q p a i ∈ S
  have edge (i j : V) (hi : q p a i ≠ z) (hj : q p a j ≠ z) (he : G.Adj i j) : P i ↔ P j := by
    by_cases heq : q p a i = q p a j
    · unfold P; rw [heq]
    exact ⟨fun hx => by_contra fun hy => hno _ hx _ hy hj ⟨heq,i,j,he,rfl,rfl⟩,
      fun hy => by_contra fun hx => hno _ hy _ hx hi ⟨Ne.symm heq,j,i,he.symm,rfl,rfl⟩⟩
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy,hy'⟩ := ho
  obtain ⟨i,rfl⟩ := onto p a x
  obtain ⟨j,rfl⟩ := onto p a y
  have hi := ne_of_mem_of_not_mem hx hz
  suffices P i ↔ P j from hy (this.mp hx)
  obtain ⟨r,rfl⟩ := onto p a z
  by_cases hr : Inner p a r
  · apply h.avoid hr P (by simp [P,q,Inner]) _ _ _ (fun h => hi (congrArg _ h))
      (fun h => hy' (congrArg _ h))
    exact fun x y hxr hyr => edge _ _ (fun he => hxr (q_unique hr he.symm).symm)
      (fun he => hyr (q_unique hr he.symm).symm)
  rw [q_none.mpr hr] at edge hi hy'
  exact h.inside P (fun x y hx hy => edge _ _ (q_ne hx) (q_ne hy)) _ _
    (by simpa using hi) (by simpa using hy')

theorem order (hc : Inner p a c) :
    ∃ f : V → ℕ, (∀ i, f p ≤ f i ∧ f a ≤ f i) ∧
      (∀ i, Inner p a i → ∃ j, G.Adj i j ∧ f j < f i) ∧
      (∀ i, i ≠ c → Inner p a i → ∃ j, G.Adj i j ∧ f i < f j) ∧
      ∀ i j, Inner p a i → i ≠ j → f i ≠ f j := by
  have hn : (neigh (contracted G p a) (q p a c)).Nonempty := by
    have hg := h.cuts {c} (singleton_nonempty _) (by simp [hc.1.symm]) (by simp [hc.2.symm])
    rw [Shore.singleton] at hg
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (neigh G c).card by omega)
    have he := mem_neigh.mp hj
    exact ⟨q p a j,mem_neigh.mpr ⟨fun h => he.ne (q_unique hc h),c,j,he,rfl,rfl⟩⟩
  obtain ⟨g,hg,hl,hu⟩ := Terminal.st h.quotient (q_ne hc) hn
  refine ⟨g ∘ q p a,?_,?_,?_,fun i j hi he h' => he (q_unique hi (hg h'))⟩
  · obtain ⟨x,_,hx⟩ := exists_min_image univ g ⟨none,mem_univ _⟩
    have he : x = none := by
      by_contra h'
      obtain ⟨y,_,hy⟩ := hl _ h'
      exact hy.not_ge (hx y (mem_univ _))
    subst x
    intro i
    simpa [Function.comp_apply,q,Inner] using hx (q p a i) (mem_univ _)
  · intro i hi
    obtain ⟨j,⟨_,x,y,hxy,hx,rfl⟩,ht⟩ := hl _ (q_ne hi)
    exact ⟨y,(q_unique hi hx.symm).symm ▸ hxy,ht⟩
  · intro i he hi
    obtain ⟨j,⟨_,x,y,hxy,hx,rfl⟩,ht⟩ := hu _ (fun h => he (q_unique hi h)) (q_ne hi)
    exact ⟨y,(q_unique hi hx.symm).symm ▸ hxy,ht⟩

end Region
end Gap.Source
