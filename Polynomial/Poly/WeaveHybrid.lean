import Poly.WeaveRounding
import Poly.WeaveInstalled

/-! # Running the mixed algorithm on an actual physical bundle table -/
namespace Poly.Weave.Hybrid
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts

theorem bounds (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (v : Fin n) (A : Outer.Table) (U tags : List ℕ) {P : Fin n → Finset X.Wire}
    (hz : Outer.Bundled (encoding h hw) P (Outer.joint (graph (graphInput G,d) w.1,A)))
    (fee : C.Piece → ℝ)
    (ht : let l := Outer.joint (graph (graphInput G,d) w.1,A)
          ∀ k, if name d C k ∈ tags then
            Earns G (fiber k) v X.level (fun i => shared ((graphInput G,d),v.val) w (state l i))
              (weight l) (station (graphInput G,d) w (name d C k)) (fee k)
          else ∃ R ⊆ ({v} : Finset (Fin n)), Mode d U X k R (fee k) P)
    (hc : ∑ k, fee k ≤ 4 * ((n:ℝ) - 1) + 2 * C.defect) :
    Bounds C (run ((graphInput G,d),v.val) w ((graph (graphInput G,d) w.1,A),U) tags) := by
  let l := Outer.joint (graph (graphInput G,d) w.1,A)
  have ha : Accounts.Law X.a X.b (weight l) (flags h hw (state l)) :=
    (order_independent X).symm.law hz.accounts
  have hp := of_modes h hw v U tags hz fee ht
  refine mixed_rows (A:=A) h hw ho ha fee hp hc ?_
  exact fun i => List.mem_map.mpr ⟨_,l.cells.get_mem i,rfl⟩

end Poly.Weave.Hybrid
