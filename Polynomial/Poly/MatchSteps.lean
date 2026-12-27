import Poly.MatchRebuild

/-! # Machines for weighted matching requests, subtraction, and separation -/
namespace Poly.Matching.Batch
open Turing.MultiTapeTM ComputableInPolyTime GraphicTSP GraphicTSP.PolyTime
open GraphicTSP.Search Cslib.Complexity

abbrev Values := List ℚ × ℚ
abbrev Stage := (MGraph × Frame) × Values × ℕ
abbrev Tickets := List Mask × Mask
abbrev TrialData := Mask × ℚ
abbrev valuesCode := encPair (encList encRat) encRat
abbrev stageCode := encPair (encPair encMGraph frameCode) (encPair valuesCode encNat)
abbrev ticketsCode := encPair (encList maskCode) maskCode
abbrev trialCode := encPair maskCode encRat
abbrev requestsCode := encPair stageCode ticketsCode

def tolls (a : Stage) (R : List Mask) : List ℕ :=
  (List.range a.2.1.1.length).map fun i =>
    (R.map fun C => C.getD i false).count true + (if a.2.1.1.getD i 0 = 0 then 1 else 0)

def choose (a : Stage) (R : List Mask) : Mask :=
  let b := GraphicTSP.Matching.edmondsAlg (a.1.1,tolls a R)
  (List.range a.2.1.1.length).map fun i => b.getD i false

def subtract (x : Values) (a : TrialData) : Values :=
  ((List.range x.1.length).map fun i =>
    x.1.getD i 0 - a.2 * (if a.1.getD i false then 1 else 0),x.2-a.2)

def probe (a : Stage) (t : TrialData) : Option Mask :=
  separate (a.1.2,subtract a.2.1 t)

def loss (a : Stage) := eps a.2.2 a.2.1.1.length

def advance (a : Stage) (u : Tickets) : Tickets :=
  let M := choose a u.1
  let c := probe a (M,loss a)
  if c.isSome then (c.getD [] :: u.1,[]) else (u.1,M)

def pick (a : Stage) := ((advance a)^[a.2.1.1.length+1] ([],[])).2

theorem tolls_time : ComputableInPolyTime (fun p : Stage × List Mask => tolls p.1 p.2)
    (encPair stageCode (encList maskCode)) (encList encUnary) := by
  unfold stageCode valuesCode maskCode tolls
  apply mapWithInput
  · polytime
  apply unary_add'
  · polytime
  apply ComputableInPolyTime.ite_decide _ (const 1) (const 0)
  apply rat_eq' _ (const 0)
  exact listGetDWithInput (fst _ _).fst'.snd'.fst'.fst' (snd _ _) 0

theorem choose_time : ComputableInPolyTime (fun p : Stage × List Mask => choose p.1 p.2)
    (encPair stageCode (encList maskCode)) maskCode := by
  have hb := Graph.blossom_machine.comp ((fst _ _).fst'.fst'.prod tolls_time)
  unfold choose
  apply mapWithInput
  · unfold stageCode valuesCode
    polytime
  exact listGetDWithInput (hb.comp (fst _ _)) (snd _ _) false

theorem subtract_time : ComputableInPolyTime (fun p : Values × TrialData => subtract p.1 p.2)
    (encPair valuesCode trialCode) valuesCode := by
  unfold subtract valuesCode trialCode maskCode
  apply ComputableInPolyTime.prod _ (rat_sub' (fst _ _).snd' (snd _ _).snd')
  apply mapWithInput
  · polytime
  apply rat_sub'
  · exact listGetDWithInput (fst _ _).fst'.fst' (snd _ _) 0
  apply rat_mul' (fst _ _).snd'.snd'
  exact ComputableInPolyTime.ite (listGetDWithInput (fst _ _).snd'.fst' (snd _ _) false)
    (const 1) (const 0)

theorem probe_time : ComputableInPolyTime (fun p : Stage × TrialData => probe p.1 p.2)
    (encPair stageCode trialCode) (encOption maskCode) :=
  separate_time.comp ((fst _ _).fst'.snd'.prod
    (subtract_time.comp ((fst _ _).snd'.fst'.prod (snd _ _))))

theorem loss_time : ComputableInPolyTime loss stageCode encRat := by
  unfold loss eps
  apply rat_div' (const 1)
  apply rat_mul' (rat_natCast.comp (snd _ _).snd')
  apply rat_add' _ (const 1)
  apply rat_natCast.comp
  apply unary_to_binary.comp
  unfold valuesCode
  polytime

theorem advance_time : ComputableInPolyTime (fun p : Stage × Tickets => advance p.1 p.2)
    requestsCode ticketsCode := by
  have hm := choose_time.comp ((fst stageCode ticketsCode).prod (snd _ _).fst')
  have hc := probe_time.comp ((fst _ _).prod (hm.prod (loss_time.comp (fst _ _))))
  unfold advance
  apply ComputableInPolyTime.ite (optionIsSome hc) _ ((snd _ _).fst'.prod hm)
  exact (cons' (optionGetDWithInput hc (const [])) (snd _ _).fst').prod (const [])

end Poly.Matching.Batch
