import Poly.AllOptions
import Poly.SheetOfferMenu
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block Gap.Slots
variable {p q : ↥(fiber k)}

namespace All
variable {α : Type} {e : α ↪ List Bool} {J : α → Job} {W : α → Solution}
    {I : α → ℕ} {O : α → Offer}

set_option maxHeartbeats 1200000

theorem proposals_time (hj : ComputableInPolyTime J e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => proposals (J a) (W a) (I a)) e (encList EOffer) := by
  have ha := fst e ETrio
  have hs := snd e ETrio
  have hd := localDrop_time (hj.comp ha) (hw.comp ha) (hi.comp ha) hs
  have hm := Remote.Offer.menu_time (hj.comp ha) (hw.comp ha) (hi.comp ha) hd
  have ht := skips3_time.comp (room_time.comp (hj.fst'.prod hi))
  refine flatMapWithInput (f:=fun a s =>
    (Remote.Offer.menu (J a) (W a) (I a) (localDrop (J a) (W a) (I a) s)).flatMap fun L =>
      [(s,0,L),(s,1,L),(s,2,L),(s,3,L)]) ht ?_
  refine flatMapWithInput (f:=fun (a : α × Trio) (L : List Sheet) =>
      [(a.2,0,L),(a.2,1,L),(a.2,2,L),(a.2,3,L)]) hm ?_
  have hb := (fst (encPair e ETrio) (encList ESheet)).snd'
  have hl := snd (encPair e ETrio) (encList ESheet)
  exact cons' (hb.prod ((const 0).prod hl)) (cons' (hb.prod ((const 1).prod hl))
    (cons' (hb.prod ((const 2).prod hl)) (cons' (hb.prod ((const 3).prod hl)) (const []))))

theorem mode_time (ho : ComputableInPolyTime O e EOffer) (i : ℕ) :
    ComputableInPolyTime (fun a => (O a).2.1 == i) e encBool := by
  have h := ho.snd'.fst'
  fun_prop

theorem same_time {H : α → MGraph} {S : α → Trio} (hh : ComputableInPolyTime H e encMGraph)
    (hs : ComputableInPolyTime S e ETrio) :
    ComputableInPolyTime (fun a => S a == keepStage (H a)) e encBool := by
  unfold keepStage
  polytime

theorem accepted_time (hj : ComputableInPolyTime J e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) (ho : ComputableInPolyTime O e EOffer) :
    ComputableInPolyTime (fun a => accepted (J a) (W a) (I a) (O a)) e encBool := by
  have hr := room_time.comp (hj.fst'.prod hi)
  have hd := localDrop_time hj hw hi ho.fst'
  have hb := (length_list ESheet).comp ho.snd'.snd'
  have hs := pruneStrong_time (pruneCut_time hr ho.fst')
  have h₀ := bool_and' (bool_and' (mode_time ho 0) hs) (canTrimWith_time hb hj hw hi hd)
  have h₁ := bool_and' (bool_and' (mode_time ho 1) (regionCheck_time hj hw hi ho.fst'))
    (canDualWith_time hj hw hi hd hb)
  have h₂ := bool_and' (bool_and' (bool_and' (mode_time ho 2) hs)
    (canStage_time hj hw hi hd)) (isEmpty' ho.snd'.snd')
  have h₃ := bool_and' (bool_and' (bool_and' (bool_and' (mode_time ho 3) hs)
    (canLeaf_time hj hw hi)) (isEmpty' ho.snd'.snd')) (same_time hr ho.fst')
  exact bool_or' (bool_or' (bool_or' h₀ h₁) h₂) h₃

theorem options_time (hj : ComputableInPolyTime J e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => options (J a) (W a) (I a)) e (encList EOffer) := by
  have ha := fst e EOffer
  exact filterWithInput (test:=fun a => accepted (J a) (W a) (I a)) (proposals_time hj hw hi)
    (accepted_time (hj.comp ha) (hw.comp ha) (hi.comp ha) (snd _ _))

theorem chosen_time (hj : ComputableInPolyTime J e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => chosen (J a) (W a) (I a)) e EOffer :=
  headD' ((0,0,0),0,[]) (options_time hj hw hi)

theorem selection_time (hj : ComputableInPolyTime J e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => selection (J a) (W a) (I a)) e EL :=
  localDrop_time hj hw hi (chosen_time hj hw hi).fst'

theorem tickets_time (hj : ComputableInPolyTime J e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => tickets (J a) (W a) (I a)) e ER := by
  have ho := chosen_time hj hw hi
  have hd := selection_time hj hw hi
  have hb := (length_list ESheet).comp ho.snd'.snd'
  exact ComputableInPolyTime.ite (mode_time ho 0) (localTickets_time hj hw hd)
    (ComputableInPolyTime.ite (mode_time ho 1) (dualTicketsWith_time hj hw hi hd hb)
      (ComputableInPolyTime.ite (mode_time ho 2) (stageTickets_time hj hw hi hd) (leafRows_time hj hw hi)))

theorem patches_time (hj : ComputableInPolyTime J e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime I e encUnary) :
    ComputableInPolyTime (fun a => patches (J a) (W a) (I a)) e (encList ESheet) := by
  have ho := chosen_time hj hw hi
  exact ComputableInPolyTime.ite (mode_time ho 3) (cons' (leafAward_time hj hw hi) (const [])) ho.snd'.snd'

end All
end Poly.Layout.Physical.Remote
