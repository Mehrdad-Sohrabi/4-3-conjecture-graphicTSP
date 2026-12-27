import Poly.UnlockLeafStation
import Poly.WeaveDelivered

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
open Poly.Unlock.Register Poly.Coupling.Physical Gap.Slots Gap.Shore

variable {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)} {v : Fin n}

variable {a b : ↥(fiber k)}
theorem leaf_pair (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Outer.Bundled (encoding h hw) P l) (hn : a ≠ b)
    (hs : PairState (C:=C) k d w v l a b)
    (ht : Unlock.Bud.Supplied (Contraction.inside k) a b) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 6 + toll X P v k) := by
  obtain ⟨s,hm,hp⟩ := hs
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := released h hw ho he hz t
  apply Earns.registered_choice (a:=a) (b:=b) (f:=Unlock.Bud.solve) h (.inr (.inr rfl))
  exact earns_leaf (u:=install (graphInput G,d) w (name d C k) t) (r:=rowAt G d w v l)
    (room_inside h k) hu (room_full h k) (packing_codes h) rfl rfl hn ht
    hz.accounts.prob s hm hp hf

end Poly.Weave.Hybrid
