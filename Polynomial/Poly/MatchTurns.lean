import Poly.MatchResolve
import Poly.MatchRetrySpec
import Poly.CoupleTime

/-! # A polynomial-time machine for all residual steps

To ensure a total polynomial bound, even on malformed data, an update
that would exceed the declared bit budget is discarded. The next file
proves this guard never fires on feasible inputs.
-/
namespace Poly.Matching.Batch
open Turing.MultiTapeTM ComputableInPolyTime GraphicTSP GraphicTSP.PolyTime
open GraphicTSP.Search Cslib.Complexity
open Poly.Coupling

abbrev Tape := (Values × ℕ) × List TrialData
abbrev tapeCode := encPair (encPair valuesCode encNat) (encList trialCode)
abbrev lawCode := Machine.encLaw maskCode

def first (a : Stage) : Tape := (a.2,[])

def record (s : Tape) (z : Mask × Ratio) : Tape :=
  let t := (z.1,z.2.1)
  ((subtract s.1.1 t,s.1.2*z.2.2),s.2 ++ [t])

def step (a : Stage) (s : Tape) : Tape :=
  if s.1.1.2 = 0 then s else record s (extractOne (a.1,s.1))

def bitsNeeded (d l : ℕ) : ℕ :=
  let b := 3*l+3
  2*(2*(2*(d*(2*b+1))+1+b)+1+l)+1+(d+1)*(2*(2*(d*3)+1+b)+1)

def budget (a : Stage) :=
  let d := a.2.1.1.length
  bitsNeeded d (a.2.2.size + d * (d+1))

def safe (a : Stage) (s : Tape) : Tape :=
  let t := step a s
  if (tapeCode t).length ≤ budget a then t else s

def payout (D : ℕ) (u : TrialData) : Cell Mask := ⟨u.1,units D u.2⟩

def close (s : Tape) : Law Mask := ⟨s.1.2,s.2.map (payout s.1.2)⟩

def machine (a : Stage) := close ((safe a)^[a.2.1.1.length+1] (first a))

theorem record_time : ComputableInPolyTime (fun p : Tape × Mask × Ratio => record p.1 p.2)
    (encPair tapeCode (encPair maskCode ratioCode)) tapeCode := by
  have ht := (snd tapeCode (encPair maskCode ratioCode)).fst'.prod (snd _ _).snd'.fst'
  unfold record
  refine ComputableInPolyTime.prod (ComputableInPolyTime.prod
    (subtract_time.comp ((fst _ _).fst'.fst'.prod ht))
    (binary_mul' (fst _ _).fst'.snd' (unary_to_binary.comp (snd _ _).snd'.snd'))) ?_
  exact listAppend' (fst _ _).snd' (cons' ht (const []))

theorem step_time : ComputableInPolyTime (fun p : Stage × Tape => step p.1 p.2)
    (encPair stageCode tapeCode) tapeCode := by
  unfold step
  apply ComputableInPolyTime.ite_decide (rat_eq' (snd _ _).fst'.fst'.snd' (const 0)) (snd _ _)
  exact record_time.comp ((snd _ _).prod
    (extractOne_time.comp ((fst _ _).fst'.prod (snd _ _).fst')))

theorem budget_time : ComputableInPolyTime budget stageCode encUnary := by
  have hd : ComputableInPolyTime (fun a : Stage => a.2.1.1.length) stageCode encUnary := by
    unfold stageCode valuesCode
    polytime
  have hs := binary_size.comp (snd (encPair encMGraph frameCode) (encPair valuesCode encNat)).snd'
  have h₁ := unary_add' hd (const 1)
  have h₂ := unary_add' hs (unary_mul' hd h₁)
  have hb := unary_add' (unary_mul' (const 3) h₂) (const 3)
  have hh {f : Stage → ℕ} (h : ComputableInPolyTime f stageCode encUnary) :=
    unary_add' (unary_mul' (const 2) h) (const 1)
  have hv := unary_add' (hh (unary_mul' hd (hh hb))) hb
  have ht := unary_add' (hh (unary_mul' hd (const 3))) hb
  exact unary_add' (hh (unary_add' (hh hv) h₂)) (unary_mul' h₁ (hh ht))

theorem guard_length {A B : Type} {e : A ↪ List Bool} {f : B ↪ List Bool}
    {cost : A → ℕ} {next old : A → B} (h : ComputableInPolyTime next e f)
    (hc : ComputableInPolyTime cost e encUnary) (ho : ComputableInPolyTime old e f) :
    ComputableInPolyTime (fun a => if (f (next a)).length ≤ cost a then next a else old a)
      e f := by
  apply ComputableInPolyTime.ite_decide _ h ho
  exact unary_le' ((encoding_length f).comp h) hc

theorem safe_time : ComputableInPolyTime (fun p : Stage × Tape => safe p.1 p.2)
    (encPair stageCode tapeCode) tapeCode := by
  exact guard_length step_time (budget_time.comp (fst stageCode tapeCode))
    (snd stageCode tapeCode)

theorem close_time : ComputableInPolyTime close tapeCode lawCode := by
  refine Machine.law_make.comp ((fst _ _).snd'.prod (mapWithInput (snd _ _) ?_))
  unfold payout units
  refine Machine.make_time (snd _ _).fst' (intBin_toNat.comp (rat_num.comp ?_))
  exact rat_mul' (rat_natCast.comp (fst _ _).fst'.snd') (snd _ _).snd'

theorem machine_time : ComputableInPolyTime machine stageCode lawCode := by
  have hc : ComputableInPolyTime (fun a : Stage => a.2.1.1.length+1) stageCode encUnary := by
    unfold stageCode valuesCode
    polytime
  have hi : ComputableInPolyTime first stageCode tapeCode := (snd _ _).prod (const [])
  have hb := unary_add' budget_time ((encoding_length tapeCode).comp hi)
  refine close_time.comp (iterateWith (step:=safe) id' hc hi safe_time hb.polyBounded ?_)
  intro a i hi'
  clear hi'
  induction i with
  | zero => exact Nat.le_add_left _ _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rw [safe]
    dsimp only
    split
    · exact Nat.le_add_right_of_le (by assumption)
    exact ih

end Poly.Matching.Batch
