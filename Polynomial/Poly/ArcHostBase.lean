import Poly.ArcHostCarry

/-! # A full host station with the earlier offers and the explicit cycle offers -/
namespace Poly.ArcHost
open Poly.Weave Poly.Trim Poly.Block Poly.Unlock Poly.Unlock.Register GraphicTSP
open GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Layout Poly.Layout.Physical Poly.Layout.Dispatch

def copied (n : ℕ) (K : MGraph) (u : Station) : Rows :=
  (tables u).map (carry n u.1.1 K)

def fresh (K : MGraph) (A : Rows) : Rows :=
  (Mandate.solid A :: ArcRun.menu A).map (encodeRow K)

def localPacking (p : Layout.Input) (i : ℕ) :=
  Seam.induced (packing p.2) (vertices p.2 i)

def augment (p : Layout.Input) (i : ℕ) (u : Station) : Station :=
  let K := fullRoom p i
  ((K,(0,0,0)),u.2.1,copied (order p.2) K u ++ fresh K (localPacking p i))

end Poly.ArcHost
