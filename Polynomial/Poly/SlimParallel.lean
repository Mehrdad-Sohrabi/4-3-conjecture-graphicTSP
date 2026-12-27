import Poly.SlimBalance
import Poly.CutSimple
namespace Poly.Slim
open GraphicTSP Poly.Cut Finset
open Poly.Suppress hiding erase
variable {G H : MGraph} {x : G.Edge → ℝ} {A : Finset ℕ} {v : ℕ}

variable {a b : ℕ} {i j : H.Edge}

theorem two_loss {B C : Finset ℕ} (hne : i ≠ j)
    (hi : i ∈ delta H A) (hj : j ∈ delta H A)
    (hi' : i ∈ delta H B) (hj' : j ∈ delta H B)
    (hc : ∀ e, e ∈ delta H C → ¬ (e ∈ delta H A ↔ e ∈ delta H B)) :
    (delta H C).card + 4 ≤ (delta H A).card + (delta H B).card := by
  have h : delta H C ⊆ (delta H A \ {i,j}) ∪ (delta H B \ {i,j}) := by
    intro e he
    have := hc e he
    simp only [mem_union,mem_sdiff,mem_insert,mem_singleton]
    grind
  have hu := (card_le_card h).trans (card_union_le _ _)
  have h₁ : ({i,j} : Finset H.Edge) ⊆ delta H A :=
    insert_subset hi (singleton_subset_iff.mpr hj)
  have h₂ : ({i,j} : Finset H.Edge) ⊆ delta H B :=
    insert_subset hi' (singleton_subset_iff.mpr hj')
  have ha := card_le_card h₁
  have hb := card_le_card h₂
  rw [card_sdiff_of_subset h₁,card_sdiff_of_subset h₂] at hu
  rw [card_pair hne] at hu ha hb
  omega

theorem disc_drop (d : Data G x) (A : Finset ℕ) (a : ℕ) :
    disc x A ≤ disc x (A.erase a) + disc x {a} := by
  unfold disc delta
  simp only [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have := sub_nonneg.mpr (d.cap e)
  simp only [mem_erase,mem_singleton]
  split_ifs <;> first | linarith | grind

theorem light_internal (d : Data G x) (q : Track x H)
    (ha : a ∈ H.verts) (hb : b ∈ H.verts)
    (ht : (delta H {a,b}).card ≤ 2) {e : G.Edge}
    (h : e ∈ delta G {a}) (hx : x e < 1) :
    s((G.ends e).1,(G.ends e).2) = s(a,b) := by
  have hs : e ∉ delta G {a,b} := by
    by_cases ho : ∃ v ∈ H.verts, v ∉ ({a,b} : Finset ℕ)
    · exact zero_of_two d q ⟨insert_subset (List.mem_toFinset.mpr ha)
        (singleton_subset_iff.mpr (List.mem_toFinset.mpr hb)),insert_nonempty _ _,ho⟩ ht e hx
    push Not at ho
    obtain ⟨h₁,h₂⟩ := q.live e hx
    exact fun hh => (boundary _).mp hh (iff_of_true (ho _ h₁) (ho _ h₂))
  simp only [boundary,mem_singleton,mem_insert] at h hs
  rw [Sym2.eq_iff]
  grind

theorem light_single (d : Data G x) (w : G.IsSimple) (q : Track x H)
    (ha : a ∈ H.verts) (hb : b ∈ H.verts)
    (ht : (delta H {a,b}).card ≤ 2) (hp : 0 < disc x {a}) :
    disc x {a} < 1 ∧ ∃ A, A ⊆ H.verts.toFinset ∧ a ∈ A ∧ b ∉ A ∧
      ((delta H A).card : ℝ) ≤ 2 + disc x A := by
  obtain ⟨e,he,hx⟩ : ∃ e ∈ delta G {a}, x e < 1 := by
    by_contra! no
    exact (not_le.mpr hp) (sum_nonpos (fun e he => sub_nonpos.mpr (no e he)))
  have hh := light_internal d q ha hb ht he hx
  constructor
  · unfold disc
    rw [sum_eq_single_of_mem e he]
    · linarith [d.pos e]
    intro f hf hn
    have hu : ¬ x f < 1 := fun h =>
      hn (unique_simple w ((light_internal d q ha hb ht hf h).trans hh.symm))
    exact sub_eq_zero.mpr (le_antisymm (le_of_not_gt hu) (d.cap f))
  obtain ⟨A,hA,h₁,h₂⟩ := q.tight e hx
  rw [Sym2.eq_iff] at hh
  rw [boundary] at h₁
  have sep : ¬ (a ∈ A ↔ b ∈ A) := by grind
  by_cases hav : a ∈ A
  · exact ⟨_,hA,hav,fun hbv => sep (iff_of_true hav hbv),h₂⟩
  refine ⟨H.verts.toFinset \ A,sdiff_subset,mem_sdiff.mpr ⟨List.mem_toFinset.mpr ha,hav⟩,?_,?_⟩
  · exact fun h => sep (iff_of_false hav (mem_sdiff.mp h).2)
  rwa [disc_flip d q,complement q.wf]

end Poly.Slim
