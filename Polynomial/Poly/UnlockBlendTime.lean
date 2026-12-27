import Poly.UnlockBlend
namespace Poly.Unlock.Seam
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Trim Poly.Layout Poly.PrismCost Poly.Block Poly.Repair Poly.Coupling.Source
open Gap.Replacement

theorem pos_time : ComputableInPolyTime (fun z : List ℕ × Edge => pos z.1 z.2)
    (encPair EL encE) encE := by unfold pos EL encE;polytime

theorem frame_time : ComputableInPolyTime frame EPart EFrame := by
  have hg := snd Trim.ER EC
  exact (away_time.prod within_time).prod ((pos_time.comp (away_time.prod hg.fst')).prod
    (pos_time.comp (within_time.prod hg.snd')))

theorem lhs_time : ComputableInPolyTime lhs EPart encMGraph :=
  graph_time.comp (induced_time.comp ((fst _ _).prod away_time))

theorem rhs_time : ComputableInPolyTime rhs EPart ERoute :=
  (induced_time.comp ((fst _ _).prod within_time)).prod
    (pos_time.comp (within_time.prod (snd Trim.ER EC).snd'))

theorem inner_time : ComputableInPolyTime inner ERoute Trim.EP := by
  have hd := Unlock.duo_time.comp (id'.prod (edges_time.comp (fst Trim.ER encE)))
  exact Unlock.choose_time.comp (id'.prod (cons' trial_time (cons' hd (const []))))

theorem data_time : ComputableInPolyTime data EPart EData :=
  (frame_time.prod lhs_time).prod (inner_time.comp rhs_time)

theorem ask_time : ComputableInPolyTime ask EInst encDuo := by
  have hh : ComputableInPolyTime (fun z : MGraph × Edge => addEdge z.1 z.2.1 z.2.2)
      (encPair encMGraph encE) encMGraph := by unfold addEdge encE;polytime
  have hp := fst EPart encE
  exact ((hh.comp (lhs_time.prod frame_time.snd'.fst')).comp hp).prod
    (pos_time.comp ((away_time.comp hp).prod (snd _ _)))

theorem paint_time : ComputableInPolyTime
    (fun z : Frame × Rows × Rows × ℕ => paint z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair EFrame (encPair Trim.ER (encPair Trim.ER encUnary))) Trim.ER := by
  unfold paint
  apply fill_time
  · unfold EFrame EL;polytime
  unfold cutCross matrixEntry boundary Gap.Replacement.first EFrame EC encE Trim.ER EL
  fun_prop

theorem expand_time : ComputableInPolyTime (fun z : Data × Order.Row => expand z.1 z.2)
    (encPair EData Order.ER) Trim.ER := by
  have hp := fst EData Order.ER
  have hh := snd EData Order.ER
  have ht : ComputableInPolyTime (fun z : Data × Order.Row => z.2.2.tail)
      (encPair EData Order.ER) EL := by unfold Order.ER EL;polytime
  have hd : ComputableInPolyTime (fun z : Data × Order.Row =>
      ((if times z.2 = 1 then z.1.2.2 else z.1.2.1),times z.2))
      (encPair EData Order.ER) (encPair Trim.ER encUnary) := by
    unfold times EData Trim.EP Order.ER;polytime
  exact paint_time.comp (hp.fst'.fst'.prod ((mat_time.comp (hp.fst'.snd'.prod ht)).prod hd))

theorem crossPairs_time : ComputableInPolyTime crossPairs EB EM := by
  unfold crossPairs EB EM Trim.EP Trim.ER EL;polytime

theorem proposals_by_time {h : Duo → List Order.Row} {f : Instance → Duo} {g : Partition → Data}
    (hh : ComputableInPolyTime h encDuo Order.EL) (hf : ComputableInPolyTime f EInst encDuo)
    (hg : ComputableInPolyTime g EPart EData) :
    ComputableInPolyTime (fun p : Instance => crossPairs ((h (f p)).map (expand (g p.1)))) EInst EM := by
  have hd := hg.comp (fst EPart encE)
  exact crossPairs_time.comp (mapWithInput (f:=fun p : Instance => expand (g p.1)) (hh.comp hf)
    (expand_time.comp ((hd.comp (fst EInst Order.ER)).prod (snd _ _))))

theorem proposals_time : ComputableInPolyTime proposals EInst EM :=
  proposals_by_time Order.roll_time ask_time data_time

theorem branches_by_time {f : Instance → List Trim.Pair} (hf : ComputableInPolyTime f EInst EM) :
    ComputableInPolyTime (fun r : Route => (guesses r.1).flatMap fun g => f ((r.1,g),r.2)) ERoute EM := by
  have hp := fst ERoute EC
  have hg := guesses_time.comp (fst Trim.ER encE)
  exact flatMapWithInput (f:=fun r g => f ((r.1,g),r.2)) hg
    (hf.comp ((hp.fst'.prod (snd _ _)).prod hp.snd'))

theorem branches_time : ComputableInPolyTime branches ERoute EM :=
  branches_by_time proposals_time

theorem whole_time : ComputableInPolyTime whole ERoute Trim.EP := by
  exact Unlock.choose_time.comp (id'.prod (cons' Unlock.solve_time branches_time))

end Poly.Unlock.Seam
