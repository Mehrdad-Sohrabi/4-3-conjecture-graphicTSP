import Poly.RedTwinLaw
import Poly.RedTwinCut

/-! # Price of the common exterior of two disjoint shores -/
namespace Poly.Unlock.RedTwin
open Finset Gap Gap.Source.Patch Gap.Links Gap.Labelled Gap.Terminal
open Poly.Unlock.Patches
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {L : Ends V E} {s t : V} {f : V → ℕ}
    {A B : E → V} {R : E → Bool} {S T : Finset V} {u v : ↥S} {x y : ↥T} {j k l m : E}
    [Fintype I] {w : I → ℝ} {C : I → E → Bool} {D : I → Bool}

lemma Rotor.remainder (h : Rotor G L s t f A B R) {Z : Finset V} (hs : s ∉ Z) (ht : t ∉ Z) :
    (∑ e, if A e ∈ Z then 0 else price R e) =
      4 * ((Fintype.card V : ℝ) - Z.card) - 2 := by
  have hi (i : V) :
      (∑ e ∈ exits A i, if A e ∈ Z then 0 else price R e) =
      (if i ∈ Z then 0 else (4:ℝ) + (if i = s then 2 else 0) - (if i = t then 4 else 0)) := by
    by_cases hv : i ∈ Z
    · rw [ite_eq_left hv]
      exact sum_eq_zero fun e he => ite_eq_left (by rw [(mem_filter.mp he).2]; exact hv)
    rw [ite_eq_right hv,← h.credit]
    exact sum_congr rfl fun e he => ite_eq_right (by rw [(mem_filter.mp he).2];exact hv)
  rw [← sum_fiberwise univ A]
  change (∑ i, ∑ e ∈ exits A i, if A e ∈ Z then 0 else price R e) = _
  simp only [hi]
  have he (i : V) :
      (if i ∈ Z then 0 else (4:ℝ) + (if i = s then 2 else 0) - (if i = t then 4 else 0)) =
      4 - (if i ∈ Z then 4 else 0) + (if i = s then 2 else 0) - (if i = t then 4 else 0) := by
    split_ifs <;> first | norm_num1 | grind
    all_goals grind
  simp only [he,sum_sub_distrib,sum_add_distrib]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp
  ring

lemma split_price (hd : Disjoint S T) (h₁ : Gate A B S u v j k) (h₂ : Gate A B T x y l m)
    (R : E → Bool) (e : E) :
    (if (A e ∈ S ∧ B e ∈ S) ∨ (A e ∈ T ∧ B e ∈ T) then 0 else price R e) =
    (if A e ∈ S ∪ T then 0 else price R e) +
      (if e = j then price R j else 0) + (if e = l then price R l else 0) := by
  have ha := h₁.out
  have hb := h₁.away
  have hc := h₂.out
  have he := h₂.away
  have hn : A e ∈ S → A e ∉ T := fun h => disjoint_left.mp hd h
  have hu := h₁.unique (e:=e)
  have hv := h₂.unique (e:=e)
  simp only [mem_union]
  split_ifs <;> grind

theorem Rotor.budget (h : Rotor G L s t f A B R)
    (hd : Disjoint S T) (hs : s ∉ S) (ht : t ∉ S) (hs' : s ∉ T) (ht' : t ∉ T)
    (h₁ : Gate A B S u v j k) (h₂ : Gate A B T x y l m) :
    (∑ e, if (A e ∈ S ∧ B e ∈ S) ∨ (A e ∈ T ∧ B e ∈ T) then 0 else price R e) ≤
      4 * ((Fintype.card V : ℝ) - S.card - T.card) + 6 := by
  have ha : s ∉ S ∪ T := by simp [hs,hs']
  have hb : t ∉ S ∪ T := by simp [ht,ht']
  simp only [split_price hd h₁ h₂ R,sum_add_distrib,h.remainder ha hb,
    card_union_of_disjoint hd,Nat.cast_add,sum_ite_eq',mem_univ,ite_true]
  have hx (e) : price R e ≤ 4 := by unfold price;split <;> norm_num
  linarith only [hx j,hx l]

end Poly.Unlock.RedTwin
