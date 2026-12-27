import Poly.SectorRoot
import Poly.SectorRebate
import Poly.SectorFloor
import Poly.OrderDraft
import Poly.QuietSheetSpec
import Gap.AccountsAppend
import Poly.ScopeKept

namespace Poly.Layout.Mandate
open Finset Gap Gap.Assembly Gap.Accounts Gap.Labelled Gap.Missing Gap.Circle.Stem Poly.Outer.Direct
open scoped Classical

variable {n : ℕ} {E I : Type} [Fintype E] [DecidableEq E] [Fintype I]
    {G : SimpleGraph (Fin n)} {a b A B : E → Fin n} {f rank : Fin n → ℕ}
    {S R U Z : Finset (Fin n)} {P : Fin n → Finset E} {C : I → E → Bool}
    {p : I → ℝ} {D F : I → Piece (Fin n)} {c d : ℝ}


variable (h : Oriented G a b A B S R f rank P p C)
include h

theorem Oriented.discount (z : Still A B S R Z C) : Passage A B Z R f P C := by
  let O := outgoing A B Z
  have hh : (Z ∩ R).card ≤ 1 := (card_le_card inter_subset_right).trans z.unique
  have h₀ := h.floor z.sub
  by_cases hr : Disjoint Z R
  · obtain ⟨v,hv,hl⟩ := exists_min_image Z f z.live
    obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp (h.outlet v (z.sub hv) (disjoint_left.mp hr hv))
    have ha : A e = v := (mem_filter.mp he).2
    have hin : A e ∈ Z := ha.symm ▸ hv
    have he' : e ∈ O := by
      refine mem_filter.mpr ⟨mem_univ _,hin,fun hb => ?_⟩
      have := h.lower e (z.sub hin) (z.sub hb)
      rw [ha] at this
      exact this.not_ge (hl _ hb)
    let r (d : E) := decide (d = e)
    refine ⟨r,?_,fun _ i => ⟨e,he',.inr (by simp [r]),fun u hu => by rw [ha]; exact hl _ hu⟩⟩
    have hprice : (∑ i ∈ O, price r i) = 2 * (O.card : ℝ) + 2 := by
      have hp (i) : price r i = 2 + (if i = e then 2 else 0 : ℝ) := by
        by_cases he : i = e <;> norm_num [price,r,he]
      simp [hp,sum_add_distrib,he',mul_comm]
    have hc : O.card ≤ 2 := (card_le_card z.subset).trans z.cut
    have hu : 2 * Z.card + O.card ≤ bill Z A P + 1 := by
      rw [disjoint_iff_inter_eq_empty.mp hr,card_empty] at h₀
      by_cases hb : O.card = 2
      · have hu := h.above z.sub (h.two_out z hb)
        rw [disjoint_iff_inter_eq_empty.mp hr,card_empty] at hu
        omega
      omega
    have hu' : 2 * (Z.card : ℝ) + O.card ≤ (bill Z A P : ℝ) + 1 := by exact_mod_cast hu
    rw [hprice]
    linarith only [hu']

  refine ⟨fun _ => false,?_,fun hd => (hr hd).elim⟩
  have hc : 2 * Z.card + O.card ≤ bill Z A P + 2 := by
    by_cases ho : O.Nonempty
    · obtain ⟨h₁,h₂⟩ := h.to_root z hr ho
      have ht := h.above z.sub h₂
      change O.card ≤ 1 at h₁
      omega
    have hx : O.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ho)
    omega
  have hc' : 2 * (Z.card : ℝ) + O.card ≤ (bill Z A P : ℝ) + 2 := by exact_mod_cast hc
  simp only [price, Bool.false_eq_true, ite_false, sum_const, nsmul_eq_mul]
  unfold O at hc'
  linarith only [hc']

end Poly.Layout.Mandate
