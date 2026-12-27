import Poly.UnlockLeafTime
import Poly.WeaveTrials

namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Unlock.Register
theorem prep_time {f : Answer} (hf : ComputableInPolyTime f Unlock.ERoute Trim.EP) :
    ComputableInPolyTime
    (fun z : Desk × Trio => prepBy f z.1.1.1 z.1.1.2 z.1.2 z.2)
    (encPair EDesk ETrio) Weave.ES := by
  have hp := (fst EBookInput encUnary).fst'
  have hi := snd EBookInput encUnary
  have hm := room_time.comp (hp.prod hi)
  have hx := fst EDesk ETrio
  unfold prepBy install
  apply (enrich_by_time hf).comp (g:=fun z : Desk × Trio =>
    (packing z.1.1.1.2, ((room z.1.1.1 z.1.2,z.2),firstExit z.1.1.1 z.1.1.2 z.1.2,[])))
  exact (((packing_time.comp hp.snd').comp hx).prod (((hm.comp hx).prod (snd EDesk ETrio)).prod
    ((first_time.comp hx).prod (const []))))

theorem group_time {f : Desk × Trio → Station}
    (hf : ComputableInPolyTime f (encPair EDesk ETrio) Weave.ES) :
    ComputableInPolyTime (fun a : Desk =>
      (trials (vertices a.1.1.2 a.2)).flatMap fun t => tables (f (a,t)))
      EDesk ER := by
  have hp := (fst EBookInput encUnary).fst'
  have hv := row_time (fibers_time.comp hp.snd') (snd _ _)
  have hl := trials_time.comp hv
  refine flatMapWithInput (f:=fun a : Desk => fun t => tables (f (a,t))) hl ?_
  exact tables_time.comp hf

theorem joint_time : ComputableInPolyTime (fun a : (Rows × Rows) × Rows =>
    a.1.1 ++ a.1.2 ++ a.2) (encPair (encPair ER ER) ER) ER := by
  unfold ER EL
  polytime

set_option maxHeartbeats 550000 in
theorem station_time : ComputableInPolyTime (fun a : Desk => station a.1.1 a.1.2 a.2)
    EDesk Weave.ES := by
  have hp := (fst EBookInput encUnary).fst'
  have hi := snd EBookInput encUnary
  have hm := room_time.comp (hp.prod hi)
  have h1 := group_time (prep_time Unlock.Seam.whole_time)
  have h2 := group_time (prep_time Unlock.Basic.weak_time)
  have h3 := group_time (prep_time Unlock.Bud.solve_time)
  have ht := joint_time.comp ((h1.prod h2).prod h3)
  unfold station
  apply Mandate.withRim_time.comp (g:=fun a : Desk => (packing a.1.1.2, rawStation a.1.1 a.1.2 a.2))
  apply ComputableInPolyTime.prod (packing_time.comp hp.snd')
  unfold rawStation groupBy
  exact (hm.prod (const (0,0,0))).prod (first_time.prod ht)

end Poly.Weave
