import Poly.CutData
/-! # Computing labelled shores and virtual children on a multi-tape machine -/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
variable {A : Type} {c : A ↪ List Bool} {g : A → MGraph} {s : A → Ids} {b : A → Bool}

theorem shores_time : ComputableInPolyTime shores encMGraph (encList E) := by
  unfold shores tests E after ids
  polytime

@[fun_prop] theorem side_time (hg : ComputableInPolyTime g c encMGraph)
    (hs : ComputableInPolyTime s c E) (hb : ComputableInPolyTime b c encBool) :
    ComputableInPolyTime (fun a => side (g a) (s a) (b a)) c E := by
  unfold side
  unfold E at *
  polytime

@[fun_prop] theorem cuts_time (hg : ComputableInPolyTime g c encMGraph)
    (hs : ComputableInPolyTime s c E) :
    ComputableInPolyTime (fun a => cuts (g a) (s a)) c E := by
  unfold cuts cross ids
  unfold E at *
  polytime

@[fun_prop] theorem pair_time (hg : ComputableInPolyTime g c encMGraph)
    (hs : ComputableInPolyTime s c E) :
    ComputableInPolyTime (fun a => pair (g a) (s a)) c encBool := by
  unfold pair
  polytime

theorem choices_time (k : ℕ) :
    ComputableInPolyTime (fun G => candidates G k) encMGraph (encList E) := by
  apply filterWithInput shores_time
  unfold good
  polytime

theorem options_time : ComputableInPolyTime options encMGraph (encList E) :=
  listAppend' (choices_time 2) (choices_time 3)

@[fun_prop] theorem local_time (hg : ComputableInPolyTime g c encMGraph)
    (hs : ComputableInPolyTime s c E) (hb : ComputableInPolyTime b c encBool) :
    ComputableInPolyTime (fun a => localIds (g a) (s a) (b a)) c E := by
  unfold localIds ids
  unfold E at *
  polytime

@[fun_prop] theorem pin_time {i : A → ℕ} (hg : ComputableInPolyTime g c encMGraph)
    (hs : ComputableInPolyTime s c E) (hb : ComputableInPolyTime b c encBool)
    (hi : ComputableInPolyTime i c encUnary) :
    ComputableInPolyTime (fun a => pin (g a) (s a) (b a) (i a)) c encUnary := by
  unfold pin
  unfold E at *
  polytime

@[fun_prop] theorem virtual_time (hg : ComputableInPolyTime g c encMGraph)
    (hs : ComputableInPolyTime s c E) (hb : ComputableInPolyTime b c encBool) :
    ComputableInPolyTime (fun a => virtuals (g a) (s a) (b a)) c (encList encDart) := by
  unfold virtuals hub encDart
  polytime

@[fun_prop] theorem child_time (hg : ComputableInPolyTime g c encMGraph)
    (hs : ComputableInPolyTime s c E) (hb : ComputableInPolyTime b c encBool) :
    ComputableInPolyTime (fun a => child (g a) (s a) (b a)) c encMGraph := by
  unfold child hub
  polytime

@[fun_prop] theorem wire_time (hg : ComputableInPolyTime g c encMGraph)
    (hs : ComputableInPolyTime s c E) :
    ComputableInPolyTime (fun a => wire (g a) (s a)) c U := by
  unfold wire U E source front ids cross
  polytime

end Poly.Cut
