import Poly.DispatchGrowth
import Poly.MarkFinish

/-! # Uniform, deterministic machine computing the augmented ear layout -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype

def layout := construct Mark.enlarged Mark.levels

theorem layout_time : ComputableInPolyTime layout EJob ESol :=
  construct_time (Mark.enlarged_time (fst _ _) (snd _ _)) (Mark.levels_time (fst _ _) (snd _ _))

theorem layout_machine : RunsInPolyTime EJob ESol layout :=
  runsInPolyTime_of_computableInPolyTime layout_time

theorem layout_correct {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n)) (o : C.Piece) :
    Complete d C o (layout (job d C o)) := by
  apply construct_correct h hg hn
  intro hint x r s q W J iw ij P Y hf he hc
  exact Mark.extension h hf he hc

end Poly.Layout.Dispatch
