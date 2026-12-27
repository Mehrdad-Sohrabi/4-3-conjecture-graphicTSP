import Poly.WeaveRoom
import Poly.UnlockRegister

/-! # Every installed member graph has exactly one label per packing edge -/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Unlock.Register

theorem room_full (h : Recorded d C) (k : C.Piece) : Full (room_inside h k) C.packing := by
  intro x y hxy
  let H := room (graphInput G,d) (name d C k)
  let z := room_inside h k
  have edge (i j : ↥(fiber k)) (hl : i.val < j.val) (ha : C.packing.Adj i.val j.val) :
      ∃ e : H.Edge, i.val = z.a e ∧ j.val = z.b e := by
    obtain ⟨e,he⟩ := List.mem_iff_get.mp
      ((in_room h k i.val j.val).mpr ⟨hl,i.property,j.property,ha⟩)
    exact ⟨e,Fin.ext (congrArg Prod.fst he.symm),Fin.ext (congrArg Prod.snd he.symm)⟩
  have hx : ∃ e : H.Edge, Joins z x.val y.val e := by
    rcases lt_or_gt_of_ne hxy.ne with hl | hl
    · obtain ⟨e,he⟩ := edge x y hl hxy
      exact ⟨e,.inl he⟩
    obtain ⟨e,he⟩ := edge y x hl hxy.symm
    exact ⟨e,.inr he⟩
  obtain ⟨e,he⟩ := hx
  refine ⟨e,he,?_⟩
  intro f hf
  change Joins z x.val y.val f at hf
  have ha : z.a f < z.b f := ascending h k f
  have hb : z.a e < z.b e := ascending h k e
  have eq : z.a f = z.a e ∧ z.b f = z.b e := by
    unfold Joins at he hf
    rcases he with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hf with ⟨h3,h4⟩|⟨h3,h4⟩ <;>
      first | exact ⟨h3.symm.trans h1,h4.symm.trans h2⟩ | omega
  have hn : H.edges.Nodup := (nodup_edgesOfInput _).filter _
  exact hn.get_inj_iff.mp (Prod.ext (congrArg Fin.val eq.1) (congrArg Fin.val eq.2))

end Poly.Weave
