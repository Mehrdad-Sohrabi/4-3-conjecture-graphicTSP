import Poly.RedRunStage

/-! # Enumerating orders of the components followed by the ordinary departure -/
namespace Poly.Layout.Mandate.Staged
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open Poly.Weave
open scoped Classical
variable {α : Type} {D : α ↪ List Bool} {p : α → Mandate.Input} {v i c : α → ℕ} {z : α → Quadruple}


open Poly.Layout.Physical.Remote

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem score_time {N a b t u : α → ℕ} {R : α → Rows} {s : α → List ℕ}
    (hN : ComputableInPolyTime N D encUnary) (hr : ComputableInPolyTime R D ER)
    (hs : ComputableInPolyTime s D EL) (ha : ComputableInPolyTime a D encUnary)
    (hb : ComputableInPolyTime b D encUnary) (ht : ComputableInPolyTime t D encUnary)
    (hu : ComputableInPolyTime u D encUnary) (hi : ComputableInPolyTime i D encUnary) :
    ComputableInPolyTime (fun x => score (N x) (R x) (s x) (a x) (b x) (t x) (u x) (i x)) D encUnary := by
  have hbase (y : α → ℕ) (hy : ComputableInPolyTime y D encUnary) :
      ComputableInPolyTime (fun x => Bipolar.rank ((R x,a x,y x),s x) (i x)) D encUnary :=
    Bipolar.rank_time ((hr.prod (ha.prod hy)).prod hs) hi
  have h₁ := hbase t ht
  have h₂ := hbase b hb
  unfold score
  fun_prop

@[fun_prop] theorem weight_time {G : α → MGraph} {s : α → List ℕ}
    (hG : ComputableInPolyTime G D encMGraph) (hs : ComputableInPolyTime s D EL)
    (hz : ComputableInPolyTime z D EQuadruple) (hi : ComputableInPolyTime i D encUnary) :
    ComputableInPolyTime (fun x => weight (G x) (s x) (z x) (i x)) D encUnary := by
  unfold weight
  fun_prop

@[fun_prop] theorem goes_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D EQuadruple) (hv : ComputableInPolyTime v D encUnary)
    (hi : ComputableInPolyTime i D encUnary) :
    ComputableInPolyTime (fun x => goes (p x) (z x) (v x) (i x)) D encBool := by
  unfold goes
  fun_prop

@[fun_prop] theorem exitsAt_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D EQuadruple) (hv : ComputableInPolyTime v D encUnary) :
    ComputableInPolyTime (fun x => exitsAt (p x) (z x) (v x)) D EL := by
  unfold exitsAt Outer.indices EL
  fun_prop

@[fun_prop] theorem amount_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D EQuadruple) (hv : ComputableInPolyTime v D encUnary) :
    ComputableInPolyTime (fun x => amount (p x) (z x) (v x)) D encUnary := by
  unfold amount
  dsimp only
  fun_prop

@[fun_prop] theorem total_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D EQuadruple) :
    ComputableInPolyTime (fun x => total (p x) (z x)) D encUnary := by
  unfold total
  fun_prop

@[fun_prop] theorem usable_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D EQuadruple) :
    ComputableInPolyTime (fun x => usable (p x) (z x)) D encBool := by
  unfold usable
  fun_prop

@[fun_prop] theorem offers_time (hp : ComputableInPolyTime p D EI)
    (hc : ComputableInPolyTime c D encUnary) :
    ComputableInPolyTime (fun x => offers (p x) (c x)) D (encList EQuadruple) := by
  have ht := stages_time.comp hp.snd'.fst'
  unfold offers
  fun_prop

@[fun_prop] theorem choices_time (hp : ComputableInPolyTime p D EI)
    (hc : ComputableInPolyTime c D encUnary) :
    ComputableInPolyTime (fun x => choices (p x) (c x)) D ER := by
  have ht := headD' (0,0,0,0) (offers_time hp hc)
  unfold choices picked ER EL
  fun_prop

end Poly.Layout.Mandate.Staged
