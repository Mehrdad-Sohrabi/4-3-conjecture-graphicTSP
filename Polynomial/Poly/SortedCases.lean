import Poly.SortedProfile

/-! # A complete rounding theorem for singleton and circuit layouts -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {f : Book} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Trim.Record} {w : Solution} {r : C.Piece} {v : Fin n}

theorem direct (h : Trim.Recorded d C) (hw : Written d C X w) (he : w = layout (job d C r))
    (hc : Circles C) (hv : C.owner v = r) (hr : X.outs r = ∅)
    (ho : ∀ k, k ≠ r → X.Outlet k)
    {P : Fin n → Finset X.Wire}
    (hq : Outer.Requests (encoding h hw) (f ((graphInput G,d),w)) P)
    (hb : Bundle P X.a X.b) (hs : Service X v P) :
    Bounds C (candidates f (graphInput G,d)) := by
  apply candidate h he
  refine paid (s:=script f (graphInput G,d) w) h (encoding h hw) (fun _ => rfl) hq hb
    (roots:=fun _ => {v}) (fun _ => Subset.rfl) ?_ (fee_bound (X:=X) (P:=P) (fun _ => {v}) hs)
  intro k
  have hd : X.Down k := by
    by_cases he : k = r
    · subst k
      exact X.closed_down _ hr
    exact (ho k he).1
  have hi : (∃ i, fiber k = {i}) ∨
      (∀ i ∈ fiber k, (X.insideAt k i).card = 2) ∧ 4 ≤ (fiber k).card := by
    exact (hc k).imp_right fun ht => ⟨fun i hi => (X.inner_card k i hi).trans (ht.1 i hi),ht.2⟩
  refine simple_mode h hd hi ?_ ?_
  · intro hn
    have hne : k ≠ r := by
      rintro rfl
      exact disjoint_left.mp hn (mem_fiber.mpr hv) (mem_singleton_self _)
    exact card_pos.mp (ho k hne).2
  intro hn
  have hm : v ∈ fiber k := by simpa using hn
  rw [← mem_fiber.mp hm];exact (show part C.packing v = r from hv).symm ▸ hr

end Poly.Layout.Physical
