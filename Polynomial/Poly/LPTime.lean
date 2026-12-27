import Poly.LPMachine
import PaperLib.Optimization.LinearProgramming.EllipsoidComplexity

/-! Unconditional time certificates for optimization and adaptive scanning
on the encoded integer systems. Their input-size bounds are
`Poly.Face.objective_length` and `Poly.Face.Adaptive.encode_size`. -/
namespace Poly.Face.Adaptive
open Cslib.Complexity PaperLib.Optimization.EllipsoidLP
open GraphicTSP Turing.MultiTapeTM

theorem initial_time :
    ComputableInPolyTime initial optimizationInput (encOption (encList encRat)) :=
  computableInPolyTime_lpMinimize

theorem initial_machine :
    RunsInPolyTime optimizationInput (encOption (encList encRat)) initial :=
  runsInPolyTime_of_computableInPolyTime initial_time

theorem thresholds_time :
    ComputableInPolyTime thresholds EI (encList encUnary) :=
  tags_time computableInPolyTime_lpFeasible

theorem thresholds_machine :
    RunsInPolyTime EI (encList encUnary) thresholds :=
  runsInPolyTime_of_computableInPolyTime thresholds_time

end Poly.Face.Adaptive
