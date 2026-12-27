import Poly.SortedOrders
import Poly.MarkClass
import Poly.PieceRoute

/-! # Pooled prices for ordered pieces -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
open Gap.Ear.Wiring

theorem offer_price {k : C.Piece} {c : ℝ}
    (h : Mandate.Price X k (decide (k = r)) c) : Offer X r k c := by
  rcases h with ⟨hk,ht⟩|h
  · exact .inr ⟨X.member k C.subcubic (three k hk),ht⟩
  exact .inl h

def Budgeted (X : Wiring C.packing G) (r : C.Piece) :=
  ∃ S : Finset C.Piece, r ∉ S ∧
    (∃ f : C.Piece → ℝ, (∀ k ∈ S, Mandate.Price X k false (f k)) ∧
      ∑ k ∈ S, f k ≤ ∑ k ∈ S, base k) ∧
    (Contraction.Plain r ∨ 1 ≤ C.allowance r) ∧
    ∀ k ∉ S, k ≠ r → X.GoodAt k ∧ Mandate.Enough X k

theorem offered_of_budget (hg : TwoConnected G) (hr : X.outs r = ∅)
    (hh : Budgeted X r) : Offered X r := by
  obtain ⟨S,hn,⟨f,hf,hb⟩,hp,ha⟩ := hh
  let c (k : C.Piece) :=
    if k ∈ S then f k else base k + 2 * C.allowance k - if k = r then (4 : ℝ) else 0
  refine ⟨c,?_,Block.Pieces.sum_budget r S hn c ?_ ?_⟩
  · intro k
    apply offer_price
    by_cases hk : k = r
    · subst k
      simp only [c,ite_eq_right hn,ite_true,decide_true]
      rw [add_sub_right_comm]
      exact Mandate.root_price hr hp
    by_cases hs : k ∈ S
    · simpa [c,hk,hs] using hf k hs
    simpa [c,hk,hs] using Mandate.good_price hg (ha k hs hk).1 (ha k hs hk).2
  · exact (sum_congr rfl fun k hk => show c k = f k from ite_eq_left hk).le.trans hb
  intro k hk
  simp [c,hk]

def OrderedPrice (C : Cover G) (d : Record) :=
  ∃ r : C.Piece, ∀ X : Wiring C.packing G,
    Written d C X (layout (job d C r)) → X.outs r = ∅ →
    (∀ i, i ≠ r → X.Outlet i) → Offered X r

theorem ordered_success (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hs : OrderedPrice C d) : Bounds C (ordered (graphInput G,d)) := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨X,hw,he,ho,_⟩ := layout_correct h hg hn r
  exact ordered_bound h hw (down he ho) (hr X hw he ho)

end Poly.Layout.Physical
