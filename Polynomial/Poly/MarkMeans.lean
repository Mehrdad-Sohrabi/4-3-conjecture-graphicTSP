import Poly.MarkStates
import Poly.WeaveFees

/-! # The cost of the actual selected exits and reserve -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section

open Poly.Weave

theorem leaving_set (X : Wiring C.packing M) (k : C.Piece) :
    X.outs k = (leaving X k).image Sum.inr := by
  ext e
  constructor
  · intro he
    obtain ⟨d,rfl,hd⟩ := X.outgoing_label _ he
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,mem_fiber.mpr hd⟩,rfl⟩
  intro he
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  exact (X.outgoing_iff k).mpr (mem_fiber.mp (mem_filter.mp hd).2)

theorem leaving_card (X : Wiring C.packing M) (k : C.Piece) :
    (leaving X k).card = (X.outs k).card := by
  rw [leaving_set, card_image_of_injective _ Sum.inr_injective]

variable {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}
  {u : Station} {r : I → Common}

omit [Fintype I] in
theorem selected_count (hx : ∀ i, Tracks X (fun e => B i (.inr e)) (r i).2.2)
    (hs : elems n u.1.1.verts = fiber k) (i : I) :
    (Poly.Weave.outgoing (r i) u.1.1.verts).length =
      ((X.outs k).filter fun e => B i e).card := by
  rw [out_count hx hs,leaving_set,card_filter,sum_image (Sum.inr_injective.injOn)]

theorem external_mean (hx : ∀ i, Tracks X (fun e => B i (.inr e)) (r i).2.2)
    (hs : elems n u.1.1.verts = fiber k) (hw : Gap.Accounts.Law X.a X.b p B) (he : X.Outlet k) :
    ∑ i, p i * (3 * ((Poly.Weave.pay (r i) u).length : ℝ)) ≤ externalBound X k := by
  unfold externalBound
  split
  · rename_i h
    have hh (i : I) : (Poly.Weave.pay (r i) u).length ≤ 2 := by
      have he := X.spoke_even h.1 (B i) (hw.even i)
      have hu := card_filter_le (X.outs k) (fun e => B i e = true)
      rw [h.2] at hu
      unfold Poly.Weave.pay
      dsimp only
      split
      · simp
      rw [selected_count hx hs]
      obtain ⟨z,hz⟩ := he
      omega
    have hb := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (show ((Poly.Weave.pay (r i) u).length : ℝ) ≤ 2 by exact_mod_cast hh i)
        (by norm_num : (0:ℝ) ≤ 3)) (hw.pos i)
    exact hb.trans (by rw [← sum_mul,hw.prob]; norm_num)
  rw [exitFee,← leaving_card]
  exact reserve_mean hx hs hw.pos hw.prob (fun e => hw.marginal (.inr e))
    (card_pos.mp (by rw [leaving_card];exact he.2))

end
end Poly.Layout.Mandate
