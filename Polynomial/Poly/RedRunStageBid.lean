import Poly.RedRunStageBase
import Poly.RedRunStageScore
import Poly.QuietRankPrice

/-! # Pruned slice orders are actually among the successful polynomial bids -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {p q c x : ↥(fiber k)} {s : Weave.Trio}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay Gap.Source Gap.Slots Gap.Shore

open Mandate.Staged

theorem stage_offer (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hy : Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2)
    (hn : 3 ≤ (fiber k).card) (hu : RedDepart X r k p q) (hne : p ≠ q)
    (hc : RedCandidate X k p q c) (hx : RedCandidate X k p q x)
    {z : Quadruple} (hz : z ∈ stages (row (fibers d) (name d C k)))
    (hf : let D := localDrop (job d C r) w (name d C k) s
          let H := Outer.Pruned.shrink (graph (graphInput G,d) w.1) D
          StageOrder (subGraph d C k s) p q c x
            (fun i => Mandate.Staged.weight H (row (fibers d) (name d C k)) z i.val.val))
    {b : ℕ}
    (ht : ((neigh (subGraph d C k s) c).card = 2 ∧ (neigh (subGraph d C k s) x).card = 2) ∨
      (1 ≤ b ∧ c=x)) :
    let D := localDrop (job d C r) w (name d C k) s
    z ∈ offers (stageInput (job d C r) w (name d C k) D) (allowance d (name d C k) + b) := by
  let D := localDrop (job d C r) w (name d C k) s
  let H := Outer.Pruned.shrink (graph (graphInput G,d) w.1) D
  let f (v : Fin n) := Mandate.Staged.weight H (row (fibers d) (name d C k)) z v.val
  have hi (v) (hv : v ∈ fiber k) (u) (hu : u ∈ fiber k) (hne : v ≠ u) : f v ≠ f u :=
    fun he => hne (congrArg Subtype.val (@hf.inj ⟨v,hv⟩ ⟨u,hu⟩ he))
  obtain ⟨A,B,hflip,hd⟩ := Mandate.Staged.direct (liveTape h hw D) f hi
  obtain ⟨he,hbill⟩ := stage_price h hw ho hy hn hu hne hc hx (f:=f) hf ht hflip hd
  dsimp only
  rw [allowance_eq h]
  exact bid (liveTape h hw D) (liveFits h hw ho k D) hz hi hflip hd he hbill

theorem stage_split (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hn : 3 ≤ (fiber k).card) (hu : RedDepart X r k p q)
    (hne : p ≠ q) (hs : RedSplit X k p q) : CanPrune canStage d C w r k := by
  obtain ⟨s,hs,hstrong,c,x,hc,hx,dc,dx,U,Y,hU,hcu,hY,hxy,hdis,hout⟩ := stage_split_support h hs
  have hb := (sub_strong h k s).mp hstrong
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hj := Shore.nonseparable hb (Shore.down hd (sub_le h k s))
  have hconn := hj.connected (by rw [Fintype.card_coe];exact hn)
  obtain ⟨hp,hv⟩ := stage_slot h hw ho r k s
  have hr := stage_slices (stage_read h hw ho r k s) hp hj hconn hne hU hcu hY hxy hdis hout
  have hh := stage_offer h hw ho hstrong hn hu hne hc hx
    (stage_installed _ (hv p) (hv q) (hv c) (hv x)) hr (b:=0) (.inl ⟨dc,dx⟩)
  have hk := (hu.2.2.resolve_left hne).2.2.2.2
  refine ⟨s,hs,hstrong,?_⟩
  rw [canStage,canStageWith,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  exact ⟨(name_inj h).ne hk,List.ne_nil_of_mem hh⟩

end Poly.Layout.Physical.Remote
