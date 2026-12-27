import Poly.LPTime
import Poly.Rational

/-! A single multi-tape algorithm for both LP phases. Input templates
specify which sums of the first rational solution control each row of
the penalty matrix. All comparisons and decisions happen inside the
machine. Neither vertex labels nor matrix indices require a promise. -/
namespace Poly.Face.Controller
open Adaptive Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GraphicTSP GraphicTSP.PolyTime

abbrev Guard := (Bool × Bool) × List ℕ
abbrev Template := List Guard × LinearInequality × LinearInequality
abbrev Initial := Instance × List ℤ
abbrev Task := Initial × ℕ × List Template × List Batch
abbrev Result := List ℚ × List ℕ
abbrev EQ := encList encRat
abbrev EG := encPair (encPair encBool encBool) (encList encUnary)
abbrev ER := encPair (encList EG) (encPair encLinearInequality encLinearInequality)
abbrev EA := encPair optimizationInput (encPair encUnary (encPair (encList ER) (encList EB)))
abbrev EZ := encPair EQ (encList encUnary)

def total (w : List ℚ) (p : List ℕ) : ℚ := (p.map (fun i => w.getD i 0)).sum

def allows (w : List ℚ) (g : Guard) : Bool :=
  let z := total w g.2
  if g.1.1 then decide (z = 0) else
    if g.1.2 then decide (3 ≤ z) else decide (z < 3)

def chooseRow (w : List ℚ) (p : Template) : LinearInequality :=
  if p.1.all (allows w) then p.2.1 else p.2.2

def build (w : List ℚ) (p : Task) : Input :=
  ((p.2.1,p.2.2.1.map (chooseRow w)), p.2.2.2)

def run (p : Task) : Result :=
  let w := (initial p.1).getD []
  (w, thresholds (build w p))

theorem total_time : ComputableInPolyTime (fun p : List ℚ × List ℕ => total p.1 p.2)
    (encPair EQ (encList encUnary)) encRat := by
  unfold total
  refine Affine.ratSum_polytime.comp (mapWithInput (snd _ _) ?_)
  exact listGetDWithInput (fst _ _).fst' (snd _ _) 0

theorem allows_time : ComputableInPolyTime (fun p : List ℚ × Guard => allows p.1 p.2)
    (encPair EQ EG) encBool := by
  have h := total_time.comp ((fst EQ EG).prod (snd EQ EG).snd')
  exact ComputableInPolyTime.ite (snd EQ EG).fst'.fst' (rat_eq' h (const 0))
    (ComputableInPolyTime.ite (snd EQ EG).fst'.snd' (rat_le' (const 3) h) (rat_lt' h (const 3)))

theorem row_time : ComputableInPolyTime (fun p : List ℚ × Template => chooseRow p.1 p.2)
    (encPair EQ ER) encLinearInequality := by
  have hg := allWithInput (test:=fun p : List ℚ × Template => allows p.1)
    (snd EQ ER).fst' (allows_time.comp ((fst _ _).fst'.prod (snd _ _)))
  exact ComputableInPolyTime.ite hg (snd EQ ER).snd'.fst' (snd EQ ER).snd'.snd'

theorem build_time : ComputableInPolyTime (fun p : List ℚ × Task => build p.1 p.2)
    (encPair EQ EA) EI := by
  have h := (snd EQ EA).snd'
  have hr := mapWithInput (f:=fun p : List ℚ × Task => chooseRow p.1) h.snd'.fst'
    (row_time.comp ((fst _ _).fst'.prod (snd _ _)))
  exact (h.fst'.prod hr).prod h.snd'.snd'

theorem run_time : ComputableInPolyTime run EA EZ := by
  have ho := initial_time.comp (fst optimizationInput
    (encPair encUnary (encPair (encList ER) (encList EB))))
  have hw := optionGetDWithInput ho (const [])
  exact hw.prod (thresholds_time.comp (build_time.comp (hw.prod id')))

theorem machine : RunsInPolyTime EA EZ run :=
  runsInPolyTime_of_computableInPolyTime run_time

end Poly.Face.Controller
