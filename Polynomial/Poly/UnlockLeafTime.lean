import Poly.UnlockLeafBlend
namespace Poly.Unlock.Bud
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Trim Poly.Layout Poly.PrismCost Poly.Block Poly.Repair Poly.Coupling.Source Poly.Unlock.Seam
open Gap.Replacement

theorem beyond_time : ComputableInPolyTime beyond EPart EL :=
  cons' (snd Trim.ER EC).snd'.fst' away_time

theorem physical_time : ComputableInPolyTime Bud.physical EPart encMGraph :=
  graph_time.comp (induced_time.comp ((fst _ _).prod beyond_time))

theorem endpoints_time : ComputableInPolyTime (fun p : Partition => (p.2.2.1,p.2.1.2))
    EPart encE :=
  (snd Trim.ER EC).snd'.fst'.prod (snd Trim.ER EC).fst'.snd'

theorem frame_time : ComputableInPolyTime Bud.frame EPart Seam.EFrame := by
  have hp := fst Trim.ER EC
  exact (beyond_time.prod within_time).prod (endpoints_time.prod
    ((snd Trim.ER EC).snd'.snd'.prod ((length_list EL).comp hp)))

theorem data_time : ComputableInPolyTime Bud.data EPart Seam.EData :=
  (Bud.frame_time.prod physical_time).prod (inner_time.comp rhs_time)

theorem ask_time : ComputableInPolyTime Bud.ask EInst encDuo := by
  have hh : ComputableInPolyTime (fun z : MGraph × Edge => addEdge z.1 z.2.1 z.2.2)
      (encPair encMGraph encE) encMGraph := by unfold addEdge encE;polytime
  have hp := fst EPart encE
  exact ((hh.comp (physical_time.prod (pos_time.comp (beyond_time.prod endpoints_time)))).comp hp).prod
    (pos_time.comp ((beyond_time.comp hp).prod (snd _ _)))

theorem paint_time : ComputableInPolyTime
    (fun z : Seam.Frame × Rows × Rows × ℕ => Bud.paint z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair Seam.EFrame (encPair Trim.ER (encPair Trim.ER encUnary))) Trim.ER := by
  unfold Bud.paint
  apply fill_time
  · unfold Seam.EFrame EC encE;polytime
  unfold slip matrixEntry link Seam.EFrame EC encE Trim.ER EL
  fun_prop

theorem expand_time : ComputableInPolyTime (fun z : Seam.Data × Order.Row => Bud.expand z.1 z.2)
    (encPair Seam.EData Order.ER) Trim.ER := by
  have hp := fst Seam.EData Order.ER
  have hh := snd Seam.EData Order.ER
  have ht : ComputableInPolyTime (fun z : Seam.Data × Order.Row => z.2.2.tail)
      (encPair Seam.EData Order.ER) EL := by unfold Order.ER EL;polytime
  have hd : ComputableInPolyTime (fun z : Seam.Data × Order.Row =>
      ((if times z.2 = 1 then z.1.2.2 else z.1.2.1),times z.2))
      (encPair Seam.EData Order.ER) (encPair Trim.ER encUnary) := by
    unfold times Seam.EData Trim.EP Order.ER;polytime
  exact Bud.paint_time.comp (hp.fst'.fst'.prod ((mat_time.comp (hp.fst'.snd'.prod ht)).prod hd))

theorem proposals_by_time {h : Duo → List Order.Row} {f : Instance → Duo} {g : Partition → Seam.Data}
    (hh : ComputableInPolyTime h encDuo Order.EL) (hf : ComputableInPolyTime f EInst encDuo)
    (hg : ComputableInPolyTime g EPart Seam.EData) :
    ComputableInPolyTime (fun p : Instance => crossPairs ((h (f p)).map (Bud.expand (g p.1)))) EInst EM := by
  have hd := hg.comp (fst EPart encE)
  exact crossPairs_time.comp (mapWithInput (f:=fun p : Instance => Bud.expand (g p.1)) (hh.comp hf)
    (Bud.expand_time.comp ((hd.comp (fst EInst Order.ER)).prod (snd _ _))))

theorem proposals_time : ComputableInPolyTime Bud.proposals EInst EM :=
  Bud.proposals_by_time Order.roll_time Bud.ask_time Bud.data_time

theorem branches_by_time {f : Instance → List Trim.Pair} (hf : ComputableInPolyTime f EInst EM) :
    ComputableInPolyTime (fun r : Route => (guesses r.1).flatMap fun g => f ((r.1,g),r.2)) ERoute EM := by
  have hp := fst ERoute EC
  have hg := guesses_time.comp (fst Trim.ER encE)
  exact flatMapWithInput (f:=fun r g => f ((r.1,g),r.2)) hg
    (hf.comp ((hp.fst'.prod (snd _ _)).prod hp.snd'))

theorem branches_time : ComputableInPolyTime Bud.branches ERoute EM :=
  Bud.branches_by_time Bud.proposals_time

theorem solve_time : ComputableInPolyTime Bud.solve ERoute Trim.EP :=
  Unlock.choose_time.comp (id'.prod (cons' whole_time ((listAppend _).comp (Bud.branches_time.prod Remove.both_time))))

end Poly.Unlock.Bud
