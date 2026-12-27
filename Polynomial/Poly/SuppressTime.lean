import Poly.Suppress
/-! # Computing a single suppression on a multi-tape machine -/
namespace Poly.Suppress
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Cut

abbrev enc := encPair encMGraph Cut.E

variable {A : Type} {c : A ↪ List Bool} {g : A → MGraph} {t : A → Ids}
    {v i : A → ℕ}

@[fun_prop] theorem pins_time (hg : ComputableInPolyTime g c encMGraph)
    (hv : ComputableInPolyTime v c encUnary) :
    ComputableInPolyTime (fun a => pins (g a) [v a] false) c Cut.E := by
  unfold pins
  polytime

@[fun_prop] theorem eligible_time (hg : ComputableInPolyTime g c encMGraph)
    (ht : ComputableInPolyTime t c Cut.E) (hv : ComputableInPolyTime v c encUnary) :
    ComputableInPolyTime (fun a => eligible (g a) (t a) (v a)) c encBool := by
  unfold eligible
  polytime

@[fun_prop] theorem candidates_time (hg : ComputableInPolyTime g c encMGraph)
    (ht : ComputableInPolyTime t c Cut.E) :
    ComputableInPolyTime (fun a => candidates (g a) (t a)) c Cut.E := by
  unfold candidates
  polytime

@[fun_prop] theorem pick_time (hg : ComputableInPolyTime g c encMGraph)
    (ht : ComputableInPolyTime t c Cut.E) :
    ComputableInPolyTime (fun a => pick (g a) (t a)) c encUnary :=
  headD' 0 (candidates_time hg ht)

@[fun_prop] theorem address_time (hg : ComputableInPolyTime g c encMGraph)
    (hv : ComputableInPolyTime v c encUnary) (hi : ComputableInPolyTime i c encUnary) :
    ComputableInPolyTime (fun a => address (g a) (v a) (i a)) c encUnary := by
  unfold address away cross
  polytime

theorem step_time :
    ComputableInPolyTime (fun a : Ids × State => next a.1 a.2) (encPair Cut.E enc) enc := by
  unfold next erase
  polytime

end Poly.Suppress
