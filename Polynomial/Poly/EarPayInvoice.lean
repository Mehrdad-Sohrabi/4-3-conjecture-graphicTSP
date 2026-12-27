import Poly.EarPayBalance
import Poly.ArmFree
import Poly.ArmRunController
import Poly.PairRunOdd

namespace Poly.Layout.Physical.ArmPay
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Gap.Circle.Stem Gap.Links
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire} {v : Fin n}

noncomputable def adjustment (X : Wiring C.packing G) (r k : C.Piece) : ℝ :=
  if k ≠ r ∧ C.Ordinary k then EarPay.rate X k - base k else 0

noncomputable def invoice (X : Wiring C.packing G) (r k : C.Piece) :=
  limit r k + adjustment X r k

theorem pool (hb : EarPay.Balanced X ({r} : Finset C.Piece)ᶜ) :
    ∑ k, invoice X r k ≤ 4 * ((n : ℝ) - 1) + 2 * C.defect := by
  have hs : ∑ k, adjustment X r k ≤ 0 := by
    unfold adjustment
    rw [← sum_filter, sum_sub_distrib,sub_nonpos]
    have he : (univ.filter (fun k => k ≠ r ∧ C.Ordinary k)) =
        (({r} : Finset C.Piece)ᶜ.filter C.Ordinary) := by
      ext k
      simp
    rw [he]
    exact hb.2.2
  unfold invoice
  rw [sum_add_distrib]
  exact (add_le_of_nonpos_right hs).trans (total_limit r)

theorem invoice_floor (hk : k ≠ r) : base k - 1 ≤ invoice X r k := by
  have hm : base k - 1 ≤ EarPay.rate X k := by unfold EarPay.rate; split_ifs <;> linarith
  have ha := Nat.cast_nonneg (α:=ℝ) (C.allowance k)
  simp only [invoice,adjustment,limit,ite_eq_right hk]
  split <;> linarith


theorem need_discount (hb : EarPay.Balanced X ({r} : Finset C.Piece)ᶜ)
    (he : invoice X r k < limit r k) :
    k ≠ r ∧ C.Ordinary k ∧ (X.outs k).card = 1 ∧
      ∃ W : Wheel G k, Three W.rim := by
  unfold invoice adjustment at he
  split at he
  · rename_i ha
    obtain ⟨hk,ho⟩ := ha
    have hh := hb.2.1 k (mem_filter.mpr ⟨by simp [hk],ho⟩)
    rcases hh with ⟨h,_⟩|⟨W,ht,⟨hx,_⟩|⟨_,hx⟩⟩
    · linarith
    · exact ⟨hk,ho,hx,W,ht⟩
    linarith
  linarith

end Poly.Layout.Physical.ArmPay
