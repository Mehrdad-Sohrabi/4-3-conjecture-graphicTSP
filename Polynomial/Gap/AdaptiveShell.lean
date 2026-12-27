import Gap.AdaptiveGlueLaw

/-! # Inserting the order of a shore into an order of its contraction -/
noncomputable section
namespace Gap.Adaptive.Cut
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {U : Finset ℕ} {z c k i : ℕ} {b : J.Edge}

structure Shell (J : MGraph) (U : Finset ℕ) (z c k : ℕ) (b : J.Edge) where
  outer : ℕ → ℕ
  source : z ∉ U
  place : k ∈ U
  target : c ∈ U → c = k
  pin : b ∈ boundary J U
  near : J.Incident b k
  constant : ∀ i ∈ U, outer i = outer k
  distinct : ∀ e, e ∉ internalLabels J U → outer (J.ends e).1 ≠ outer (J.ends e).2
  high : ∀ e : J.Edge, rear outer e = z ↔ J.Incident e z
  low : ∀ e : J.Edge, e ∉ internalLabels J U → rear outer e ≠ c
  gate : ∀ e ∈ boundary J U, rear outer e ∈ U ↔ e = b ∧ c ≠ k
  sizes : ∀ v ∈ J.verts, v ∉ U → v ≠ z → v ≠ c →
    (outgoing J outer v).card = 1 ∨ (outgoing J outer v).card = 2

namespace Shell
variable (L : Shell J U z c k b) (R : Placement (graph J U z) z k)

def gap := 1 + ∑ i ∈ U, R.rank i
def offset (i : ℕ) := if i ∈ U then R.rank i else 0
def rank (i : ℕ) := gap R * L.outer i + offset R i
lemma lt_iff {v w} (h : L.outer v ≠ L.outer w) :
    L.rank R v < L.rank R w ↔ L.outer v < L.outer w := by
  have bd (i) : offset R i < gap R := by
    unfold offset gap
    split
    · rename_i hi
      have := single_le_sum (s := U) (f := R.rank) (fun _ _ => Nat.zero_le _) hi
      omega
    omega
  have up {i j} (h : L.outer i < L.outer j) : L.rank R i < L.rank R j := by
    have hh := Nat.mul_le_mul_left (gap R) (show L.outer i + 1 ≤ L.outer j from h)
    rw [Nat.mul_add,Nat.mul_one] at hh
    have := bd i
    unfold rank
    omega
  exact ⟨fun he => lt_of_not_ge fun hg => he.asymm (up (lt_of_le_of_ne hg h.symm)),up⟩

lemma same_rear {f} (hf : f ∉ internalLabels J U) :
    rear (L.rank R) f = rear L.outer f := by
  unfold rear
  simp only [L.lt_iff R (L.distinct f hf).symm]

lemma inner_rear (e : (graph J U z).Edge) (he : old e ∈ internalLabels J U) :
    rear (L.rank R) (old e) = rear R.rank e := by
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp he).2
  simp [rear,ends,rep,rank,offset,h₁,h₂,L.constant _ h₁,L.constant _ h₂]

lemma down (e : J.Edge) : L.rank R (front (L.rank R) e) < L.rank R (rear (L.rank R) e) := by
  have hn : L.rank R (J.ends e).1 ≠ L.rank R (J.ends e).2 := by
    by_cases hi : e ∈ internalLabels J U
    · have ht : e ∈ touched J U := mem_touch.mpr (.inl (mem_filter.mp hi).2.1)
      obtain ⟨f,rfl⟩ := exists_old z ht
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
      have hd := R.down f
      simp only [front,rear,ends,rep,h₁,h₂,ite_true] at hd
      simp only [rank,offset,h₁,h₂,ite_true,L.constant _ h₁,L.constant _ h₂]
      split at hd <;> omega
    have hh := L.distinct e hi
    rcases lt_or_gt_of_ne hh with h|h
    · exact ((L.lt_iff R hh).mpr h).ne
    exact ((L.lt_iff R hh.symm).mpr h).ne.symm
  unfold rear front
  split <;> omega

lemma outside (hi : i ∉ U) : outgoing J (L.rank R) i = outgoing J L.outer i := by
  ext f
  rw [mem_out,mem_out]
  by_cases hf : f ∈ internalLabels J U
  · have hh (r) : rear r f ≠ i := fun he => hi (he ▸ ((inside_ends U r f).mp hf).1)
    exact iff_of_false (hh _) (hh _)
  rw [L.same_rear R hf]

lemma internal_of (hv : i ∈ U) (hn : i ≠ k) {f} (he : rear (L.rank R) f = i) :
    f ∈ internalLabels J U := by
  by_contra h
  rw [L.same_rear R h] at he
  have hu : rear L.outer f ∈ U := he.symm ▸ hv
  have hw : front L.outer f ∉ U := fun hw => h ((inside_ends _ _ _).mpr ⟨hu,hw⟩)
  have hb : f ∈ boundary J U := mem_filter.mpr ⟨mem_univ _,
    InducedRim.cross (ends_oriented L.outer f) hu hw⟩
  have eq := ((L.gate _ hb).mp hu).1
  have hi : J.Incident f k := eq.symm ▸ L.near
  rcases (incident L.outer f _).mp hi with hh|hh
  · exact hn (he.symm.trans hh.symm)
  · exact hw (hh ▸ L.place)

lemma inner_out (hv : i ∈ U) (hn : i ≠ k) :
    (outgoing J (L.rank R) i).card = (outgoing (graph J U z) R.rank i).card := by
  symm
  apply card_bij (fun e _ => old e)
  · intro e he
    have hi := mem_out.mp he
    have hb : old e ∉ boundary J U := by
      intro h
      have hz := (R.high e).mpr ((hub_incident L.source e).mpr h)
      exact L.source (hz ▸ hi.symm ▸ hv)
    have hm := mem_touch.mp (old_mem e)
    rw [Cubic3.cross_mem] at hb
    have ht : old e ∈ internalLabels J U := mem_filter.mpr ⟨mem_univ _,by tauto⟩
    exact mem_out.mpr ((L.inner_rear R e ht).trans hi)
  · exact fun _ _ _ _ h => old_inj h
  · intro f hf
    have ht := L.internal_of R hv hn (mem_out.mp hf)
    obtain ⟨e,rfl⟩ := exists_old z (mem_touch.mpr (.inl (mem_filter.mp ht).2.1))
    exact ⟨e,mem_out.mpr ((L.inner_rear R e ht).symm.trans (mem_out.mp hf)),rfl⟩

lemma pin_out (f) : rear (L.rank R) f = k ↔ f = b ∧ c ≠ k := by
  constructor
  · intro he
    have ht : f ∉ internalLabels J U := by
      intro h
      obtain ⟨e,rfl⟩ := exists_old z (mem_touch.mpr (.inl (mem_filter.mp h).2.1))
      exact R.low e ((L.inner_rear R e h).symm.trans he)
    rw [L.same_rear R ht] at he
    have hi : rear L.outer f ∈ U := he.symm ▸ L.place
    have hn : front L.outer f ∉ U := fun hw => ht ((inside_ends _ _ _).mpr ⟨hi,hw⟩)
    exact (L.gate _ (mem_filter.mpr ⟨mem_univ _,InducedRim.cross
      (ends_oriented L.outer f) hi hn⟩)).mp hi
  rintro ⟨rfl,hne⟩
  rw [L.same_rear R (InducedRim.outside (mem_filter.mp L.pin).2)]
  have hh := (L.gate _ L.pin).mpr ⟨rfl,hne⟩
  rcases (incident L.outer f _).mp L.near with h|h
  · exact h.symm
  exact (InducedRim.outside (mem_filter.mp L.pin).2 ((inside_ends _ _ _).mpr
    ⟨hh,h ▸ L.place⟩)).elim

def combine : Placement J z c where
  rank := L.rank R
  down := L.down R
  high e := by
    have eq := Finset.ext_iff.mp (L.outside R L.source) e
    rw [mem_out,mem_out] at eq
    exact eq.trans (L.high e)
  low e := by
    intro he
    by_cases h : c ∈ U
    · have hh := L.target h
      exact ((L.pin_out R e).mp (he.trans hh)).2 hh
    have hn : e ∉ internalLabels J U := fun he' =>
      h (he ▸ ((inside_ends _ (L.rank R) _).mp he').1)
    exact L.low _ hn ((L.same_rear R hn).symm.trans he)
  interior i hi hz hc := by
    by_cases hu : i ∈ U
    · by_cases hk : i = k
      · subst i
        left
        exact card_eq_one.mpr ⟨b,by ext f;rw [mem_out,L.pin_out,mem_singleton]; tauto⟩
      rw [L.inner_out R hu hk]
      exact R.interior _ ((mem_graph _).mpr (.inr hu)) hz hk
    rw [L.outside R hu]
    exact L.sizes _ hi hu hz hc

end Shell
end Gap.Adaptive.Cut
