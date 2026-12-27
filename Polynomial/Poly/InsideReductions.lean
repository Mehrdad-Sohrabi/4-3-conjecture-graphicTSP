import Poly.InsideOrdinary
import Poly.RingRunFailure

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Gap.Ear.Wiring

def Rebated (d : Record) (X : Wiring C.packing G) (w : Solution) (r k : C.Piece) :=
  Loans.Borrow d X w r k ∧ ¬ Mandate.ClosedSite X k (base k - 1) ∧
    (Mandate.TwoSite X k (base k - 1) ∨ Mandate.ThreeSite X k (base k - 1))

def InnerFailure (d : Record) (X : Wiring C.packing G) (w : Solution) (r k : C.Piece) :=
  (Leaves d C w r k ∧ PriceFailure X r k) ∨ Rebated d X w r k

theorem clear_internal (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P
      (Outer.joint (alternate (job d C r) w).1))
    (hi : ∀ k, Leaves d C w r k → ∀ y ∈ fiber k, P y = X.requestAt k y)
    (ha : ∀ k, Leaves d C w r k → Mandate.Remaining X r k)
    (hs : ∀ k, ¬ InnerFailure d X w r k) : Loans.InteriorCosts d X w r v := by
  constructor
  · intro k hk
    exact price_without_gap h hw hm hv hz (hi k hk) (ha k hk)
      (fun hf => hs k (.inl ⟨hk,hf⟩))
  intro k hk
  have hc : Mandate.ClosedSite X k (base k - 1) := by
    by_contra h'
    apply hs k
    refine .inr ⟨hk,h',?_⟩
    rcases hk.2.2.2.2 with ht|ht|ht
    · exact .inl ht
    · exact .inr ht
    exact (h' ht).elim
  exact closed_rows h hw (down hm.1 hm.2.1) hz (hm.2.1 k hk.2.1) hk.2.2.1 hc

def InnerBlocker (d : Record) (C : Cover G) (r : C.Piece) :=
  let w := layout (job d C r)
  ∃ X : Wiring C.packing G, Written d C X w ∧ Normal X r ∧
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ ∧ ¬ InternalPool d X w r ∧
    ∃ k, InnerFailure d X w r k


end Poly.Layout.Physical
