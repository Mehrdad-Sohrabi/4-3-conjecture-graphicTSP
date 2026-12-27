import Poly.MatchAtoms
import Poly.MatchBits

/-! # Perturbing cut capacities by a unit star -/
namespace Poly.Matching.Cuts
open Finset
variable {V : Type} [DecidableEq V] {r : V} {f : Finset V → ℚ}
  {A B S : Finset V} {u v x y : V}
variable {E : Type} [Fintype E] [Fintype V] (a b : E → V) (z : Point E)

def edges (A : Finset V) : Finset E :=
  univ.filter fun e => ((a e ∈ A) ↔ (b e ∉ A))

def weight (A : Finset V) := row (edges a b A) z.r

def scale {V : Type} [Fintype V] (z : Point E) : ℚ := (denom z : ℚ) * ((Fintype.card V : ℚ) + 1)

def aug (A : Finset V) := scale (V:=V) z * weight a b z A + A.card

omit [Fintype V] in
theorem weight_grid (A : Finset V) : Grid (denom z) (weight a b z A) := by
  choose g hg using (denom_ok z).edge
  refine ⟨∑ e ∈ edges a b A, g e,?_⟩
  simp only [weight,row,mul_sum,hg,Int.cast_sum]

omit [DecidableEq V] in
theorem scale_pos : 0 < scale (V:=V) z := by
  have := (denom_ok z).pos
  unfold scale
  positivity

theorem aug_order (h : aug a b z A ≤ aug a b z B) :
    weight a b z A ≤ weight a b z B := by
  by_contra! ht
  have hg := ((weight_grid a b z A).sub (weight_grid a b z B)).unit (denom_ok z).pos
    (sub_pos.mpr ht)
  have hc : (B.card:ℚ) ≤ (Fintype.card V:ℚ) := by exact_mod_cast card_le_univ B
  have hl := mul_le_mul_of_nonneg_right hg (show (0:ℚ) ≤ Fintype.card V + 1 by positivity)
  unfold aug scale at h
  linarith [show (0:ℚ) ≤ A.card by positivity]

theorem aug_distinct (h : A ⊂ B) : aug a b z A ≠ aug a b z B := by
  intro he
  have hh := le_antisymm (aug_order a b z he.le) (aug_order a b z he.ge)
  unfold aug at he
  rw [hh] at he
  have : (A.card:ℚ) < B.card := by exact_mod_cast card_lt_card h
  linarith

theorem weight_compl (A : Finset V) : weight a b z Aᶜ = weight a b z A := by
  have : edges a b Aᶜ = edges a b A := by
    ext e
    simp [edges]
    tauto
  rw [weight,this,weight]

omit [Fintype V] in
theorem weight_sum (A : Finset V) :
    weight a b z A = ∑ e, if (a e ∈ A ↔ b e ∉ A) then z.r e else 0 := by
  rw [weight,row,edges,sum_filter]

omit [Fintype V] in
theorem weight_submod (hp : ∀ e, 0 ≤ z.r e) (A B : Finset V) :
    weight a b z (A ∩ B) + weight a b z (A ∪ B) ≤ weight a b z A + weight a b z B := by
  simp only [weight_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases h₁ : a e ∈ A <;> by_cases h₂ : a e ∈ B <;>
    by_cases h₃ : b e ∈ A <;> by_cases h₄ : b e ∈ B <;>
    simp [h₁,h₂,h₃,h₄] <;> linarith [hp e]

theorem weight_posimod (hp : ∀ e, 0 ≤ z.r e) (A B : Finset V) :
    weight a b z (A \ B) + weight a b z (B \ A) ≤ weight a b z A + weight a b z B := by
  have h := weight_submod a b z hp A Bᶜ
  rw [weight_compl _ _ _ B,show A ∪ Bᶜ = (B \ A)ᶜ by ext; simp; tauto,
    weight_compl,show A ∩ Bᶜ = A \ B by ext; simp] at h
  exact h

theorem aug_good (hp : ∀ e, 0 ≤ z.r e) : Canonical (aug a b z) := by
  refine ⟨?_,?_,fun _ _ => aug_distinct a b z⟩
  · intro A B
    have hc : ((A ∪ B).card:ℚ) + (A ∩ B).card = A.card + (B.card:ℚ) :=
      by exact_mod_cast card_union_add_card_inter A B
    unfold aug
    linarith [mul_le_mul_of_nonneg_left (weight_submod a b z hp A B) (scale_pos (V:=V) z).le]
  intro A B hi
  have hc : ((A \ B).card:ℚ) + (B \ A).card < (A.card:ℚ) + B.card := by
    have h₁ := card_sdiff_add_card_inter A B
    have h₂ := card_sdiff_add_card_inter B A
    have h₃ := card_pos.mpr hi
    rw [inter_comm B] at h₂
    exact_mod_cast (show (A \ B).card + (B \ A).card < A.card + B.card by omega)
  unfold aug
  linarith [mul_le_mul_of_nonneg_left (weight_posimod a b z hp A B) (scale_pos (V:=V) z).le]

end Poly.Matching.Cuts
