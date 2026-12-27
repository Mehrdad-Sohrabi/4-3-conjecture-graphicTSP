import Poly.MatchSteps

/-! # Reset arithmetic on masks -/
namespace Poly.Matching.Batch
open Turing.MultiTapeTM ComputableInPolyTime GraphicTSP GraphicTSP.PolyTime
open GraphicTSP.Search Cslib.Complexity

abbrev Flag := Bool × Mask
abbrev Ratio := ℚ × ℕ
abbrev Request := Stage × Mask
abbrev flagCode := encPair encBool maskCode
abbrev ratioCode := encPair encRat encUnary
abbrev requestCode := encPair stageCode maskCode

def candidates (x : Values) (M : Mask) : List ℚ :=
  x.2 :: ((List.range x.1.length).filter (fun i => M.getD i false)).map
    (fun i => x.1.getD i 0)

def maxCap (x : Values) (M : Mask) : ℚ := (argminBy id (candidates x M)).getD 0

def slope (M C : Mask) :=
  ((List.range M.length).map fun i => C.getD i false && M.getD i false).count true - 1

def excess (x : Values) (C : Mask) :=
  ((List.range x.1.length).map fun i => if C.getD i false then x.1.getD i 0 else 0).sum - x.2

def amount (p : Request) (s : Flag) : Ratio :=
  if s.1 then (excess p.1.2.1 s.2 / slope p.2 s.2,slope p.2 s.2)
  else (maxCap p.1.2.1 p.2,1)

def retry (p : Request) (s : Flag) : Flag :=
  let c := probe p.1 (p.2,(amount p s).1)
  if c.isSome then (true,c.getD []) else s

def resolve (p : Request) : Ratio :=
  amount p ((retry p)^[p.1.2.1.1.length] (false,[]))

theorem maxCap_time : ComputableInPolyTime (fun p : Values × Mask => maxCap p.1 p.2)
    (encPair valuesCode maskCode) encRat := by
  have hc : ComputableInPolyTime (fun p : Values × Mask => candidates p.1 p.2)
      (encPair valuesCode maskCode) (encList encRat) := by
    unfold candidates valuesCode maskCode
    apply cons' (fst _ _).snd'
    apply mapWithInput
    · polytime
    exact listGetDWithInput (fst _ _).fst'.fst' (snd _ _) 0
  exact optionGetDWithInput (argminBy' (key:=fun _ => id) hc (snd _ _) rat_lt) (const 0)

theorem slope_time : ComputableInPolyTime (fun p : Mask × Mask => slope p.1 p.2)
    (encPair maskCode maskCode) encUnary := by
  unfold slope maskCode
  polytime

theorem excess_time : ComputableInPolyTime (fun p : Values × Mask => excess p.1 p.2)
    (encPair valuesCode maskCode) encRat := by
  unfold excess valuesCode maskCode
  apply rat_sub' _ (fst _ _).snd'
  apply Poly.Affine.ratSum'
  apply mapWithInput
  · polytime
  exact ComputableInPolyTime.ite (listGetDWithInput (fst _ _).snd' (snd _ _) false)
    (listGetDWithInput (fst _ _).fst'.fst' (snd _ _) 0) (const 0)

theorem amount_time : ComputableInPolyTime (fun p : Request × Flag => amount p.1 p.2)
    (encPair requestCode flagCode) ratioCode := by
  have hs := slope_time.comp ((fst requestCode flagCode).snd'.prod (snd _ _).snd')
  have he := excess_time.comp ((fst requestCode flagCode).fst'.snd'.fst'.prod (snd _ _).snd')
  unfold amount
  apply ComputableInPolyTime.ite (snd _ _).fst'
  · exact (rat_div' he (rat_natCast.comp (unary_to_binary.comp hs))).prod hs
  exact (maxCap_time.comp ((fst _ _).fst'.snd'.fst'.prod (fst _ _).snd')).prod (const 1)

theorem retry_time : ComputableInPolyTime (fun p : Request × Flag => retry p.1 p.2)
    (encPair requestCode flagCode) flagCode := by
  have hc := probe_time.comp ((fst _ _).fst'.prod ((fst _ _).snd'.prod amount_time.fst'))
  exact ComputableInPolyTime.ite (optionIsSome hc)
    ((const true).prod (optionGetDWithInput hc (const []))) (snd _ _)

end Poly.Matching.Batch
