import Poly.MatchAttempts
import Poly.MatchPick
import Poly.MatchPickSpec

/-! # Bounded retries and complete one-step extraction -/
namespace Poly.Matching.Batch
open Turing.MultiTapeTM ComputableInPolyTime GraphicTSP GraphicTSP.PolyTime
open GraphicTSP.Search Cslib.Complexity

theorem chosen_time : ComputableInPolyTime chosen stageCode maskCode := by
  unfold chosen normalize
  apply mapWithInput
  · unfold stageCode valuesCode
    polytime
  exact listGetDWithInput (pick_time.comp (fst _ _)) (snd _ _) false

theorem resolve_time : ComputableInPolyTime resolve requestCode ratioCode := by
  have hc : ComputableInPolyTime (fun p : Request => p.1.2.1.1.length)
      requestCode encUnary := by
    unfold requestCode stageCode valuesCode
    polytime
  refine amount_time.comp (id'.prod (iterate_bounded (step:=retry) (init:=fun _ => (false,[]))
    id' hc (const _) retry_time (fun p _ s => s.2.length ≤ p.1.2.1.1.length)
    (by simp) ?_ 4 1 ?_))
  · intro p i s _ hs
    simp only [retry]
    cases h : probe p.1 (p.2,(amount p s).1) with
    | some c => exact probe_length h
    | none => exact hs
  intro p i s _ hs
  have h := stage_length p.1
  have hm := length_encList_bool_le _ hs
  change (maskCode s.2).length ≤ _ at hm
  rw [length_encPair,length_encBool,length_encPair,pow_one]
  omega

def extractOne (a : Stage) : Mask × Ratio := (chosen a,resolve (a,chosen a))

theorem extractOne_time : ComputableInPolyTime extractOne stageCode (encPair maskCode ratioCode) :=
  chosen_time.prod (resolve_time.comp (id'.prod chosen_time))

end Poly.Matching.Batch
