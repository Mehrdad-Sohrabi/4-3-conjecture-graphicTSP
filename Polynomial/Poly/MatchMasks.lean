import Poly.MatchMachine

/-! # Decoding pair-cut LP outputs as vertex masks -/
namespace Poly.Matching.Batch
open Finset GraphicTSP GraphicTSP.Search Graph
variable {G : MGraph} (hG : G.WF) (x : Point G.Edge) (r : Vertex G)

def coord (hG : G.WF) (v : Vertex G) : ℕ :=
  ((colIndex hG).atIndex.symm (.inl v)).val

def order (hG : G.WF) : List ℕ :=
  List.ofFn fun i => coord hG ((vertexIndex hG).atIndex i)

def mark (hG : G.WF) (S : Finset (Vertex G)) : Mask :=
  List.ofFn fun i => decide ((vertexIndex hG).atIndex i ∈ S)

def arc (hG : G.WF) (x : Point G.Edge) (e : G.Edge) : Arc :=
  ((((vertexIndex hG).atIndex.symm (left hG e)).val,
    ((vertexIndex hG).atIndex.symm (right hG e)).val),x.r e)

def arcs (hG : G.WF) (x : Point G.Edge) := List.ofFn (arc hG x)

def setup (hG : G.WF) (x : Point G.Edge) (r : Vertex G) : Setup :=
  ((order hG,coord hG r),(Cuts.pairs (vertices G)).map fun p => LPData hG x r p.1 p.2)

def prepare (hG : G.WF) (x : Point G.Edge) (r : Vertex G) : Input :=
  (setup hG x r,mark hG {r},arcs hG x,x.mass)

def solver (hG : G.WF) : LPSolver G :=
  Linear.program integerSolve (rowIndex hG) (colIndex hG)

def side (hG : G.WF) (x : Point G.Edge) (r : Vertex G) (p : Vertex G × Vertex G) :=
  Linear.solveCut (solver hG) (Cuts.leftEnd (left hG)) (Cuts.rightEnd (right hG) r)
    (Cuts.perturbed (Vertex G) x) p.1 p.2

theorem bit_of_lp (p : Vertex G × Vertex G) (v : Vertex G) :
    (signs (LPData hG x r p.1 p.2)).getD (coord hG v) false = decide (v ∈ side hG x r p) := by
  have mapget (y : List ℚ) (i : ℕ) :
      (y.map fun w => decide (0 < w)).getD i false = decide (0 < y.getD i 0) := by
    by_cases hi : i < y.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getD_eq_getElem _ _ hi]
    simp [List.getD,List.getElem?_eq_none (by omega : y.length ≤ i)]
  rw [signs,mapget]
  simp only [side,Linear.solveCut,Linear.support,mem_filter,mem_univ,true_and]
  rfl

theorem project_eq (p : Vertex G × Vertex G) :
    project (order hG,coord hG r) (signs (LPData hG x r p.1 p.2)) =
    mark hG (Cuts.orient r (side hG x r p)) := by
  rw [project,order,mark,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,bit_of_lp]
  unfold Cuts.orient
  split <;> simp_all

theorem masks_eq :
    allMasks (setup hG x r) =
    (Cuts.pool (left hG) (right hG) x r (Linear.solveCut (solver hG)) (vertices G)).map (mark hG) := by
  simp only [allMasks,setup,List.map_map,Cuts.pool]
  exact List.map_congr_left (fun p _ => project_eq hG x r p)

theorem mark_at (S : Finset (Vertex G)) (v : Vertex G) :
    (mark hG S).getD ((vertexIndex hG).atIndex.symm v).val false = decide (v ∈ S) := by
  simp [mark,List.getD]

theorem cross_eq (S : Finset (Vertex G)) (e : G.Edge) :
    crosses (mark hG S) (arc hG x e) =
      decide (e ∈ Cuts.edges (left hG) (right hG) S) := by
  simp only [crosses,arc,mark_at]
  by_cases h : left hG e ∈ S <;> by_cases h' : right hG e ∈ S <;>
    simp [Cuts.edges,h,h']

theorem price_eq (S : Finset (Vertex G)) :
    price (arcs hG x) (mark hG S) = Cuts.weight (left hG) (right hG) x S := by
  rw [price,arcs,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,cross_eq,decide_eq_true_eq]
  change ∑ e : G.Edge, (if e ∈ Cuts.edges (left hG) (right hG) S then x.r e else 0) = _
  simp [Cuts.weight,row]

end Poly.Matching.Batch
