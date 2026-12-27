import Poly.LPConcrete
import Poly.LPBatchResult
import Poly.LPBatchSize

/-!
Two calls at the level of machine interfaces. First minimize on the
flow formulation. Then pass the classified vertex and edge data to one
adaptive scan, whose output is a list of unary thresholds.
-/
namespace Poly.Face.Adaptive
open Finset Cslib.Complexity PaperLib.Optimization.EllipsoidLP Gap

def initial (p : Instance × List ℤ) : Option (List ℚ) :=
  lpMinimize p.1.1 p.1.2 p.2

def feasible (p : Instance) : Bool := lpFeasible p.1 p.2
def thresholds : Input → List ℕ := tags feasible

theorem feasible_sound : Sound feasible := fun n C => lpFeasible_eq_true_iff n C

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (a : Index V)

omit [Fintype V] in
theorem initial_eq (s : V) :
    readFlow (decodeQ a.cells.atIndex ((initial (objectiveData a G s)).getD [])) =
      firstLP a G s := rfl

theorem feasible_eq {c : Mask V} {x : Mat V} (hn : 2 ≤ Fintype.card V)
    (h : Describes c x) :
    feasible ∘ system a c = nextLP a c := by
  funext rows
  exact Bool.eq_iff_iff.mpr ((answers a c feasible feasible_sound hn h rows).trans
    (nextLP_correct a hn h rows).symm)

theorem thresholds_eq (z : V → V → ℚ) (D : List (V × V)) (hn : 2 ≤ Fintype.card V) :
    recover D (thresholds (encode a (classify z) D)) =
      select (Fintype.card V) D (nextLP a (classify z)) := by
  rw [thresholds,recover_tags,a.size_eq,feasible_eq a hn (describes_classify z)]

def onBlock (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (D : List (V × V)) :=
  let ws := (initial (objectiveData a G s)).getD []
  let x := readFlow (decodeQ a.cells.atIndex ws)
  let ns := thresholds (encode a (classify x) D)
  (x, recover D ns)

theorem onBlock_eq (s : V) (D : List (V × V)) (hn : 2 ≤ Fintype.card V) :
    onBlock a G s D = compute a G s D := by
  simp only [onBlock,initial_eq,thresholds_eq a _ _ hn,compute]

theorem onBlock_correct (hg : TwoConnected G) (hn : 4 ≤ Fintype.card V) (s : V)
    {D : List (V × V)} (hd : Enumerates G D) :
    let x := realify (onBlock a G s D).1
    let z := realify (onBlock a G s D).2
    Feasible G x ∧ Capped x ∧ cost x = LP G ∧ HalfOptimal x z ∧
      penalty z ≤ 2 * (LP G - Fintype.card V) := by
  rw [onBlock_eq a s D (by omega)]
  exact compute_correct a hg hn s hd

end Poly.Face.Adaptive
