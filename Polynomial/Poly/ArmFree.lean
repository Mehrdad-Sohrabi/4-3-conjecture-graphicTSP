import Poly.InsideBlocker

/-! # A switched one-exit circle works with arbitrary requests -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {r k : C.Piece}
    {Q : Fin n → Finset X.Wire} {v : Fin n} {U U' : List ℕ}

theorem arm_free (hk : k ≠ r) (hc : C.circlePart k)
    (ho : (X.outs k).card = 1) (hd : X.Down k) (hu : name d C k ∈ U) :
    Mode d U X k ∅ (limit r k) Q := by
  have hi (i) (hi : i ∈ fiber k) : (X.insideAt k i).card = 2 :=
    (X.inner_card k i hi).trans (hc.1 i hi)
  apply Loans.mode_mono (c:=Outer.Direct.fee X Q k ∅)
  · rw [Mode,ite_eq_left hu]
    exact ordinary_fee hd hi hc.2 (fun _ => card_pos.mp (by omega))
  rw [Outer.Direct.fee,ho,limit,ite_eq_right hk,base]
  have hz : (0 : ℝ) ≤ C.allowance k := by positivity
  split <;> push_cast <;> linarith

theorem arm_free_owner (_hv : C.owner v = r) (hk : k ≠ r) (hc : C.circlePart k)
    (ho : (X.outs k).card = 1) (hd : X.Down k) (hu : name d C k ∈ U) :
    Mode d U X k ∅ (limit r k) Q :=
  arm_free hk hc ho hd hu

theorem mode_append {R : Finset (Fin n)} {z : ℝ}
    (hm : Mode d U X k R z Q) (hn : name d C k ∉ U') :
    Mode d (U ++ U') X k R z Q := by
  simpa only [Mode,List.mem_append,hn,or_false] using hm

end Poly.Layout.Physical
