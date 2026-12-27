import Poly.PairRunCases

/-! # Income for odd wheels at the internal gates -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Gap.Circle.Stem Gap.Missing Gap.Links
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b : ↥(fiber k)} {z : ℝ}

/-- The odd-cycle saving holds for any number of exits. -/
theorem odd_income (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (ord : C.Ordinary k)
    (W : Wheel G k) (ht : Three W.rim) :
    InnerEarns d X w v l k (Wiring.base k - 5 + Mandate.exitFee X k) := by
  rcases Mandate.odd_entry (X:=X) W ht le_rfl with hs|hs|hs
  · exact two_rows h hw hm hk hz hi ord hs (.inr (.inl ⟨ht.1,le_rfl⟩))
  · exact internal_trio h hw hm hk hz hi ord hs
  exact closed_rows h hw (down hm.1 hm.2.1) hz (hm.2.1 k hk) ord hs

theorem odd_income_one (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (ord : C.Ordinary k)
    (W : Wheel G k) (ht : Three W.rim) (ho : (X.outs k).card = 1) :
    InnerEarns d X w v l k (Wiring.base k - 1) := by
  apply InnerEarns.mono (odd_income h hw hm hk hz hi ord W ht)
  norm_num [Mandate.exitFee,ho]
  linarith

theorem odd_income_two (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (ord : C.Ordinary k)
    (W : Wheel G k) (ht : Three W.rim) (ho : (X.outs k).card = 2) :
    InnerEarns d X w v l k (Wiring.base k + 1) := by
  apply InnerEarns.mono (odd_income h hw hm hk hz hi ord W ht)
  norm_num [Mandate.exitFee,ho]
  linarith

end Poly.Layout.Physical
