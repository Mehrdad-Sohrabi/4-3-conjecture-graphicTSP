import Poly.MatchSteps

/-! # Bounded request iteration -/
namespace Poly.Matching.Batch
open Turing.MultiTapeTM ComputableInPolyTime GraphicTSP GraphicTSP.PolyTime
open GraphicTSP.Search Cslib.Complexity

theorem probe_length {a : Stage} {t : TrialData} {C : Mask} (h : probe a t = some C) :
    C.length ≤ a.2.1.1.length := by
  unfold probe separate select at h
  dsimp only at h
  split at h
  · cases h
    simp [rebuild,subtract]
  contradiction

theorem stage_length (a : Stage) : a.2.1.1.length ≤ (stageCode a).length := by
  have h := length_le_length_encList encRat a.2.1.1
  simp only [stageCode,valuesCode,length_encPair]
  omega

theorem pick_time : ComputableInPolyTime pick stageCode maskCode := by
  have hc : ComputableInPolyTime (fun a : Stage => a.2.1.1.length + 1) stageCode encUnary := by
    unfold stageCode valuesCode
    polytime
  refine ComputableInPolyTime.snd' (iterate_bounded (step:=advance) (init:=fun _ => ([],[]))
    id' hc (const _) advance_time (fun a i s =>
      s.1.length ≤ i ∧ (∀ c ∈ s.1, c.length ≤ a.2.1.1.length) ∧ s.2.length ≤ a.2.1.1.length)
    (by simp) ?_ 25 2 ?_)
  · rintro a i ⟨R,m⟩ _ ⟨h₁,h₂,_⟩
    simp only [advance]
    cases h : probe a (choose a R,loss a) with
    | none => exact ⟨Nat.le_succ_of_le h₁,h₂,by simp [choose]⟩
    | some c =>
      refine ⟨Nat.succ_le_succ h₁,?_,Nat.zero_le _⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hh
      · exact probe_length h
      exact h₂ z hh
  rintro a i s hi ⟨h₁,h₂,h₃⟩
  have h := stage_length a
  have h₄ := length_encList_le' maskCode s.1
    (fun c hc => length_encList_bool_le c ((h₂ c hc).trans h))
    (h₁.trans (hi.trans (Nat.succ_le_succ h)))
  have h₅ := length_encList_bool_le _ (h₃.trans h)
  rw [length_encPair]
  change (maskCode s.2).length ≤ _ at h₅
  nlinarith

end Poly.Matching.Batch
