import Poly.ArcHostBatch

/-! # A full host station with the earlier offers and the explicit cycle offers -/
namespace Poly.ArcHost
open Poly.Weave Poly.Trim Poly.Block Poly.Unlock Poly.Unlock.Register GraphicTSP
open GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Layout Poly.Layout.Physical Poly.Layout.Dispatch

theorem augment_time {f : Desk → Station} (hf : ComputableInPolyTime f EDesk Weave.ES) :
    ComputableInPolyTime (fun a : Desk => augment a.1.1 a.2 (f a)) EDesk Weave.ES := by
  have hp := (fst EBookInput encUnary).fst'
  have hi := snd EBookInput encUnary
  have hm := fullRoom_time.comp (hp.prod hi)
  have hv := row_time (fibers_time.comp hp.snd') hi
  have ha := Seam.induced_time.comp ((packing_time.comp hp.snd').prod hv)
  have hx := copied_time.comp ((order_time.comp hp.snd').prod (hm.prod hf))
  have hy := fresh_time.comp (hm.prod ha)
  unfold augment localPacking
  dsimp only
  exact (hm.prod (const (0,0,0))).prod (hf.snd'.fst'.prod (listAppend' hx hy))

theorem augment_machine {f : Desk → Station} (hf : ComputableInPolyTime f EDesk Weave.ES) :
    RunsInPolyTime EDesk Weave.ES (fun a => augment a.1.1 a.2 (f a)) :=
  runsInPolyTime_of_computableInPolyTime (augment_time hf)

end Poly.ArcHost
