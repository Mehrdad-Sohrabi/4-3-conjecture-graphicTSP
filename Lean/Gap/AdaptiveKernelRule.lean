import Gap.AdaptiveOutside

/-! # A label identity for every adaptive choice in the kernel -/
noncomputable section
namespace Gap.Adaptive.Peripheral
open Finset GraphicTSP GraphicTSP.Matching Obstruction
open scoped Classical
variable {J : MGraph} {S T : Finset ℕ} {z c : ℕ} {b : J.Edge}

def reserved (r : ℕ → ℕ) (f : J.Edge) : ℝ :=
  if (outgoing J r (rear r f)).card = 1 then 1 else 0

def coefficient (P : Plan J z c S T) (f : J.Edge) : ℝ :=
  if (J.ends f).1 ∈ S ∨ (J.ends f).2 ∈ S then 0
  else if f ∈ internalLabels J T then 1 else reserved P.h f

def bonus (K : Choices J z c S T) (f : J.Edge) : ℝ :=
  if ht : T = {c} then
    let y : Fork T c := ⟨c,ht.symm ▸ mem_singleton_self _,Or.inr ht⟩
    mark (K.D y).left f + mark (K.D y).right f
  else 0

def branch (y : Fork T c) (f : J.Edge) : ℝ :=
  if f ∈ internalLabels J T ∧ J.Incident f y.val then 1 else 0

namespace Plan
variable (P : Plan J z c S T) (K : Choices J z c S T) (x : Meet S z) (y : Fork T c)
    (A : Zones J b z c S T)
include A

lemma pair_rule (f : J.Edge) :
    mark (K.D y).left f + mark (K.D y).right f = bonus K f + branch y f := by
  unfold bonus
  split
  · rename_i h
    have eq (i : Fork T c) : y = i := by
      have he (j : Fork T c) : j.val = c := mem_singleton.mp (h ▸ j.property.1)
      exact Subtype.ext ((he _).trans (he _).symm)
    have hn : f ∉ internalLabels J T := by
      have := A.kernel.wf.fst_ne_snd f
      simp [internalLabels,h]
      grind
    dsimp only
    rw [eq ⟨c,h.symm ▸ mem_singleton_self _,Or.inr h⟩]
    simp [branch,hn]
  · rename_i hn
    have H := (A.finish.resolve_right hn).induced
    have hh := (K.D y).cycle H y.property.1 f
    have := (K.D y).lr
    unfold branch mark
    split_ifs <;> grind

lemma spare_rule (f : J.Edge) :
    mark (K.C x).spare f = if rear (P.rank x y) f = x.val then 1 else 0 := by
  have hx := (mem_erase.mp x.property).2
  have eq : f = (K.C x).spare ↔ rear (P.rank x y) f = x.val := by
    constructor
    · intro he
      have hi : J.Incident f x.val := he.symm ▸ (K.C x).at_spare
      have hn : f ∉ internalLabels J S := he.symm ▸ (K.C x).off
      rcases (incident (P.rank x y) f _).mp hi with h|h
      · exact h.symm
      have hf : front (P.rank x y) f ∈ S := h ▸ hx
      exact (hn ((inside_ends _ (P.rank x y) _).mpr ⟨P.src_max x y A f hf,hf⟩)).elim
    · intro he
      have hi := (incident (P.rank x y) f x.val).mpr (.inl he.symm)
      apply Eq.symm
      apply (K.C x).unique A.start.induced hx _ hi
      rw [cross_ends (ends_oriented (P.rank x y) f),he]
      refine iff_of_true hx (fun hf => ?_)
      have hn := (vertices A.kernel.wf (ends_oriented (P.rank x y) f)).2.2
      have hh := P.down x y A f
      rw [he] at hn hh
      exact hh.asymm ((P.src_lt x y A hx hf).mpr ((P.inner₁ x).low _ hf hn.symm))
  unfold mark
  simp only [eq]

lemma branch_rule (f : J.Edge) :
    branch y f = if rear (P.rank x y) f ∈ T ∧ rear (P.rank x y) f = y.val then 1 else 0 := by
  have eq : (f ∈ internalLabels J T ∧ J.Incident f y.val) ↔
      rear (P.rank x y) f ∈ T ∧ rear (P.rank x y) f = y.val := by
    rw [← P.dst_min x y A f,incident (P.rank x y)]
    refine ⟨?_,fun h => ⟨h.1,.inl h.2.symm⟩⟩
    rintro ⟨ht,he|he⟩
    · exact ⟨ht,he.symm⟩
    have hn := (vertices A.kernel.wf (ends_oriented (P.rank x y) f)).2.2
    have hh := P.down x y A f
    rw [← he] at hn hh
    exact (hh.asymm ((P.dst_lt x y A ht y.property.1).mpr ((P.inner₂ y).high _ ht hn))).elim
  unfold branch
  simp only [eq]

lemma balance (f : J.Edge) :
    reserved (P.rank x y) f + mark (K.D y).left f + mark (K.D y).right f =
    (coefficient P f + bonus K f) + mark (K.C x).spare f := by
  rw [add_assoc,pair_rule K y A,P.spare_rule K x y A,P.branch_rule x y A]
  have hx := (mem_erase.mp x.property).2
  have hn := (mem_erase.mp x.property).1
  have he : ((J.ends f).1 ∈ S ∨ (J.ends f).2 ∈ S) ↔ rear (P.rank x y) f ∈ S := by
    have hh := P.src_max x y A f
    have hd := ends_oriented (P.rank x y) f
    rcases hd with h|h <;> rw [h] <;> grind
  unfold coefficient
  simp only [he,← P.dst_min x y A]
  let u := rear (P.rank x y) f
  by_cases hs : u ∈ S
  · have ht := disjoint_left.mp A.separate hs
    unfold reserved
    by_cases hz : u = z
    · have he : u ≠ x.val := by grind
      rw [ite_eq_left hs,ite_eq_right he,ite_eq_right (show ¬(u ∈ T ∧ u = y.val) from fun h => ht h.1),show rear (P.rank x y) f = z from hz,P.first_exits x y A]
      norm_num
    rw [ite_eq_left hs,ite_eq_right (show ¬(u ∈ T ∧ u = y.val) from fun h => ht h.1),P.src_exits x y A hs hz]
    split_ifs <;> grind
  have hu : u ≠ x.val := fun he => hs (he.symm ▸ hx)
  rw [ite_eq_right hs,ite_eq_right hu]
  by_cases ht : u ∈ T
  · unfold reserved
    rw [ite_eq_left ht,P.dst_exits x y A ht (P.not_last x y A f)]
    split_ifs <;> grind
  rw [ite_eq_right ht,ite_eq_right (fun h => ht h.1)]
  have he' := (P.fixed_rear x y A hs ht f).mp rfl
  unfold reserved
  rw [he',P.fixed_exits x y A hs ht]
  ring

end Plan
end Gap.Adaptive.Peripheral
