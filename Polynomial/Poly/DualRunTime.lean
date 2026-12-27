import Poly.DualRun

/-! # Enumerating two-sink orders by a bipolar rank on the contracted graph -/
namespace Poly.Layout.Mandate.Two
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open Poly.Weave
open scoped Classical
variable {α : Type} {D : α ↪ List Bool} {p : α → Mandate.Input} {v i c : α → ℕ} {z : α → Trio}

@[fun_prop] theorem redirect_time (hp : ComputableInPolyTime c D encUnary)
    (ha : ComputableInPolyTime v D encUnary) (hi : ComputableInPolyTime i D encUnary) :
    ComputableInPolyTime (fun x => redirect (c x) (v x) (i x)) D encUnary := by
  unfold redirect
  fun_prop

@[fun_prop] theorem splice_time {N : α → ℕ} {R : α → Rows} {s : α → List ℕ}
    (hN : ComputableInPolyTime N D encUnary) (hr : ComputableInPolyTime R D ER)
    (hs : ComputableInPolyTime s D EL) (hp : ComputableInPolyTime c D encUnary)
    (ha : ComputableInPolyTime v D encUnary) :
    ComputableInPolyTime (fun x => splice (N x) (R x) (s x) (c x) (v x)) D ER := by
  unfold splice ER EL
  fun_prop

@[fun_prop] theorem weight_time {G : α → MGraph} {s : α → List ℕ}
    (hG : ComputableInPolyTime G D encMGraph) (hs : ComputableInPolyTime s D EL)
    (hz : ComputableInPolyTime z D ETrio) (hi : ComputableInPolyTime i D encUnary) :
    ComputableInPolyTime (fun x => weight (G x) (s x) (z x) (i x)) D encUnary := by
  have hu : ComputableInPolyTime (fun x =>
      Bipolar.rank ((splice (G x).verts.length (adjacency (G x)) (s x) (z x).1 (z x).2.1,
        (z x).1,(z x).2.2), (s x).map (redirect (z x).1 (z x).2.1)) (i x)) D encUnary := by
    apply Bipolar.rank_time _ hi
    unfold Bipolar.ED Bipolar.EB EL
    fun_prop
  unfold weight
  fun_prop

@[fun_prop] theorem goes_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D ETrio) (hv : ComputableInPolyTime v D encUnary)
    (hi : ComputableInPolyTime i D encUnary) :
    ComputableInPolyTime (fun x => goes (p x) (z x) (v x) (i x)) D encBool := by
  unfold goes
  fun_prop

@[fun_prop] theorem exitsAt_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D ETrio) (hv : ComputableInPolyTime v D encUnary) :
    ComputableInPolyTime (fun x => exitsAt (p x) (z x) (v x)) D EL := by
  unfold exitsAt Outer.indices EL
  fun_prop

@[fun_prop] theorem amount_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D ETrio) (hv : ComputableInPolyTime v D encUnary) :
    ComputableInPolyTime (fun x => amount (p x) (z x) (v x)) D encUnary := by
  unfold amount
  dsimp only
  fun_prop

@[fun_prop] theorem total_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D ETrio) :
    ComputableInPolyTime (fun x => total (p x) (z x)) D encUnary := by
  unfold total
  fun_prop

@[fun_prop] theorem usable_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D ETrio) :
    ComputableInPolyTime (fun x => usable (p x) (z x)) D encBool := by
  unfold usable
  fun_prop

@[fun_prop] theorem offers_time (hp : ComputableInPolyTime p D EI)
    (hc : ComputableInPolyTime c D encUnary) :
    ComputableInPolyTime (fun x => offers (p x) (c x)) D (encList ETrio) := by
  have ht := trials_time.comp hp.snd'.fst'
  unfold offers
  fun_prop

@[fun_prop] theorem choices_time (hp : ComputableInPolyTime p D EI)
    (hc : ComputableInPolyTime c D encUnary) :
    ComputableInPolyTime (fun x => choices (p x) (c x)) D ER := by
  have ht := headD' (0,0,0) (offers_time hp hc)
  unfold choices picked ER EL
  fun_prop

end Poly.Layout.Mandate.Two
