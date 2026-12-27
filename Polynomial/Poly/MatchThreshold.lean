import Poly.MatchLinear

/-! # Rounding a minimum potential without searching thresholds

The positive support itself is optimal. Peel an arbitrarily small
positive multiple of its indicator from the potential. Each edge's
absolute difference splits exactly by this operation.
-/
namespace Poly.Matching.Linear
open Finset Cuts
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {a b : E → V} {s t : V} {z : Point E}
variable {p : V → ℚ} {δ : ℚ}

def support (p : V → ℚ) := univ.filter fun v => 0 < p v

def peel (p : V → ℚ) (δ : ℚ) (i : V) :=
  (p i - δ * bit (support p) i) / (1 - δ)

omit [Fintype E] [DecidableEq V] in
theorem delta_exists (hp : Potential a b s t p) :
    ∃ δ : ℚ, 0 < δ ∧ δ < 1 ∧ ∀ i, 0 < p i → δ ≤ p i := by
  have hs : s ∈ support p := by simp [support,hp.src]
  obtain ⟨i,hi,hmin⟩ := exists_min_image (support p) p ⟨s,hs⟩
  have hi' := (mem_filter.mp hi).2
  refine ⟨p i / 2,by linarith,by linarith [(hp.box i).2],?_⟩
  intro j hj
  linarith [hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩)]

omit [Fintype E] in
theorem peel_ok (hp : Potential a b s t p) (hδ : δ < 1)
    (h : ∀ i, 0 < p i → δ ≤ p i) : Potential a b s t (peel p δ) := by
  have hpos := sub_pos.mpr hδ
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases hv : 0 < p v
    · simp only [peel,bit,support,mem_filter,mem_univ,hv,true_and,ite_true,mul_one]
      exact ⟨div_nonneg (sub_nonneg.mpr (h _ hv)) hpos.le,
        (div_le_iff₀ hpos).mpr (by linarith [(hp.box v).2])⟩
    have he := le_antisymm (not_lt.mp hv) (hp.box _).1
    simp [peel,bit,support,he]
  · simp [peel,bit,support,hp.src,div_self hpos.ne']
  simp [peel,bit,support,hp.dst]

omit [Fintype E] in
theorem peel_edge (hp : Potential a b s t p) (hδ : δ < 1)
    (h : ∀ i, 0 < p i → δ ≤ p i) (i j : V) :
    δ * |bit (support p) i - bit (support p) j| +
    (1-δ) * |peel p δ i - peel p δ j| = |p i - p j| := by
  have ht := sub_pos.mpr hδ
  have he (k) : (1-δ)*peel p δ k = p k - δ * bit (support p) k := by
    rw [peel,mul_div_cancel₀ _ ht.ne']
  have hm : (1-δ) * |peel p δ i - peel p δ j| =
      |(1-δ)*peel p δ i - (1-δ)*peel p δ j| := by
    rw [← mul_sub,abs_mul,abs_of_pos ht]
  rw [hm,he,he]
  by_cases hi : 0 < p i
  · by_cases hj : 0 < p j
    · simp [bit,support,hi,hj]
    have hj' := le_antisymm (not_lt.mp hj) (hp.box j).1
    simp [bit,support,hi,hj',abs_of_nonneg (sub_nonneg.mpr (h i hi)),abs_of_pos hi]
  have hi' := le_antisymm (not_lt.mp hi) (hp.box i).1
  by_cases hj : 0 < p j
  · simp [bit,support,hi',hj,abs_of_nonpos (sub_nonpos.mpr (h j hj)),abs_of_pos hj]
  have hj' := le_antisymm (not_lt.mp hj) (hp.box j).1
  simp [bit,support,hi',hj']

omit [Fintype V] in
theorem bit_weight (a b : E → V) (z : Point E) (S : Finset V) :
    energy a b z (bit S) = weight a b z S := by
  rw [energy,weight_sum]
  apply sum_congr rfl
  intro e _
  by_cases h : a e ∈ S <;> by_cases h' : b e ∈ S <;> simp [bit,h,h']

theorem energy_le (hp : Potential a b s t p)
    (hm : ∀ q, Potential a b s t q → energy a b z p ≤ energy a b z q) :
    weight a b z (support p) ≤ energy a b z p := by
  obtain ⟨δ,hd,hd',h⟩ := delta_exists hp
  have hcost := hm _ (peel_ok hp hd' h)
  have he : δ * weight a b z (support p) + (1-δ)*energy a b z (peel p δ) = energy a b z p := by
    rw [← bit_weight]
    simp only [energy,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [mul_left_comm δ,mul_left_comm (1-δ),← mul_add,peel_edge hp hd' h]
  have hx := mul_le_mul_of_nonneg_left hcost (sub_nonneg.mpr hd'.le)
  apply le_of_mul_le_mul_left _ hd
  linarith

end Poly.Matching.Linear
