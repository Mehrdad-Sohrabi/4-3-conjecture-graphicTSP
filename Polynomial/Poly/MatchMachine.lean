import Poly.MatchCosts
import Poly.MatchEllipsoid
import Poly.Rational
import GraphicTSP.Found.PolyTime.Search

/-! # A multi-tape routine for a batch of rendered pair-cut LPs

The lists of vertex and endpoint positions are supplied in unary. The
capacities, objective coefficients and optimization outputs use binary.
-/
namespace Poly.Matching.Batch
open Turing.MultiTapeTM ComputableInPolyTime GraphicTSP GraphicTSP.PolyTime
open GraphicTSP.Search Cslib.Complexity PaperLib.Optimization.EllipsoidLP

abbrev Query := (ℕ × List LinearInequality) × List ℤ
abbrev Arc := (ℕ × ℕ) × ℚ
abbrev Setup := (List ℕ × ℕ) × List Query
abbrev Input := Setup × List Bool × List Arc × ℚ
abbrev Mask := List Bool

abbrev maskCode := encList encBool
abbrev arcCode := encPair (encPair encUnary encUnary) encRat
abbrev setupCode := encPair (encPair (encList encUnary) encUnary) (encList Poly.Face.optimizationInput)
abbrev inputCode := encPair setupCode (encPair maskCode (encPair (encList arcCode) encRat))

def signs (q : Query) : Mask :=
  ((lpMinimize q.1.1 q.1.2 q.2).getD []).map (fun w => decide (0 < w))

def project (p : List ℕ × ℕ) (y : Mask) : Mask :=
  p.1.map fun j => y.getD j false != y.getD p.2 false

def allMasks (p : Setup) : List Mask :=
  p.2.map fun q => project p.1 (signs q)

def crosses (m : Mask) (e : Arc) := m.getD e.1.1 false != m.getD e.1.2 false

def price (a : List Arc) (m : Mask) : ℚ :=
  (a.map fun e => if crosses m e then e.2 else 0).sum

def options (p : Input) : List Mask :=
  ((allMasks p.1).filter (fun m => decide (m.count true % 2 = 1))) ++ [p.2.1]

def best (p : Input) := (argminBy (price p.2.2.1) (options p)).getD []

def select (p : Input) : Option Mask :=
  let m := best p
  if price p.2.2.1 m < p.2.2.2 then some (p.2.2.1.map (crosses m)) else none

theorem signs_time : ComputableInPolyTime signs Poly.Face.optimizationInput maskCode := by
  unfold signs maskCode
  exact mapWithInput (optionGetDWithInput Graph.cut_machine (const []))
    (rat_lt' (const 0) (snd _ _))

theorem project_time : ComputableInPolyTime
    (fun p : (List ℕ × ℕ) × Mask => project p.1 p.2)
    (encPair (encPair (encList encUnary) encUnary) maskCode) maskCode := by
  unfold project maskCode
  polytime

theorem allMasks_time : ComputableInPolyTime allMasks setupCode (encList maskCode) := by
  unfold allMasks
  exact mapWithInput (snd _ _) (project_time.comp
    ((fst setupCode _).fst'.prod (signs_time.comp (snd _ _))))

theorem price_time : ComputableInPolyTime (fun p : List Arc × Mask => price p.1 p.2)
    (encPair (encList arcCode) maskCode) encRat := by
  unfold price
  apply Poly.Affine.ratSum'
  unfold crosses arcCode maskCode
  polytime

theorem options_time : ComputableInPolyTime options inputCode (encList maskCode) := by
  unfold options
  have hf := allMasks_time.comp (fst setupCode (encPair maskCode (encPair (encList arcCode) encRat)))
  unfold inputCode maskCode at *
  polytime

theorem best_time : ComputableInPolyTime best inputCode maskCode := by
  unfold best
  have hprice : ComputableInPolyTime (fun p : Input × Mask => price p.1.2.2.1 p.2)
      (encPair inputCode maskCode) encRat :=
    price_time.comp ((fst inputCode maskCode).snd'.snd'.fst'.prod (snd _ _))
  exact optionGetDWithInput (argminBy' options_time hprice rat_lt) (const [])

theorem select_time : ComputableInPolyTime select inputCode (encOption maskCode) := by
  have hcost : ComputableInPolyTime (fun p : Input => price p.2.2.1 (best p))
      inputCode encRat :=
    price_time.comp ((snd _ _).snd'.fst'.prod best_time)
  have htest := rat_lt' hcost (snd _ _).snd'.snd'
  unfold select
  apply ComputableInPolyTime.ite_decide htest _ (const none)
  apply (optionSome _).comp
  apply mapWithInput (snd _ _).snd'.fst'
  have hb := best_time.comp (fst inputCode arcCode)
  unfold crosses arcCode maskCode at *
  polytime

end Poly.Matching.Batch
