import Poly.MatchFrame
import Poly.MatchScan

/-! # Correctness of the capacity-to-odd-cut machine -/
namespace Poly.Matching.Batch
open Finset GraphicTSP GraphicTSP.Search Graph
variable {G : MGraph} (hG : G.WF) (x : Point G.Edge) (r : Vertex G)

def recipe (hG : G.WF) : List (Bool × ℕ) := List.ofFn fun i =>
  match (colIndex hG).atIndex i with
  | .inl _ => (false,0)
  | .inr (.inl e) => (true,e.val)
  | .inr (.inr _) => (false,1)

def frame (hG : G.WF) (r : Vertex G) : Frame :=
  let zero : Point G.Edge := ⟨fun _ => 0,0⟩
  (((order hG,coord hG r),
    (Cuts.pairs (vertices G)).map fun p => (LPData hG zero r p.1 p.2).1),
    mark hG {r},List.ofFn (fun e => (arc hG zero e).1),recipe hG)

def update (hG : G.WF) (x : Point G.Edge) (r : Vertex G) : Update :=
  (frame hG r,List.ofFn x.r,x.mass)

theorem multiplier_eq :
    multiplier (update hG x r) = Cuts.scale (V:=Vertex G) x := by
  simp only [multiplier,update,frame,order,List.length_ofFn,List.map_cons,List.prod_cons,
    List.map_ofFn,List.prod_ofFn,Cuts.scale,denom,Function.comp_apply,(vertexIndex hG).size_eq]

theorem graph_objective (s t : Vertex G) :
    let L := Linear.matrix (Cuts.leftEnd (left hG)) (Cuts.rightEnd (right hG) r)
      (Cuts.perturbed (Vertex G) x) s t
    ∀ j, Linear.objective L j = (L.obj j).num := by
  intro L j
  let u : Point (Linear.Cols (Vertex G) (Labels G)) := ⟨L.obj,0⟩
  have hden (k) : (u.r k).den = 1 := by
    rcases k with v | (e | v)
    · rfl
    · obtain ⟨a,ha⟩ := (denom_ok x).edge e
      have he : u.r (.inr (.inl e)) = (↑(a * (Fintype.card (Vertex G) + 1)) : ℚ) := by
        change ((denom x:ℚ) * ((Fintype.card (Vertex G):ℚ)+1)) * x.r e = _
        push_cast
        rw [← ha]
        ring
      rw [he,Rat.den_intCast]
    rfl
  have hd : denom u = 1 := by
    rw [denom]
    simp only [hden,prod_const_one,mul_one]
    rfl
  change Linear.integral (denom u) (L.obj j) = _
  simp [Linear.integral,hd]

theorem queryCosts_eq (s t : Vertex G) :
    queryCosts (update hG x r) = (LPData hG x r s t).2 := by
  change (recipe hG).map (coefficient (update hG x r)) = _
  simp only [recipe,List.map_ofFn,LPData,Linear.cutData,Poly.Face.coeffs]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,graph_objective,coefficient,multiplier_eq]
  rcases hh : (colIndex hG).atIndex i with v | (e | v)
  · rfl
  · change (Cuts.scale (V:=Vertex G) x * (List.ofFn x.r).getD e.val 0).num = _
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
    rfl
  rfl

theorem constants_eq (s t : Vertex G) (y : Point G.Edge) :
    (LPData hG x r s t).1 = (LPData hG y r s t).1 := by
  have H : Linear.integerMatrix
      (Linear.matrix (Cuts.leftEnd (left hG)) (Cuts.rightEnd (right hG) r)
        (Cuts.perturbed (Vertex G) x) s t) = Linear.integerMatrix
      (Linear.matrix (Cuts.leftEnd (left hG)) (Cuts.rightEnd (right hG) r)
        (Cuts.perturbed (Vertex G) y) s t) := by
    funext i
    rcases i with k | ⟨j,b⟩
    · rfl
    cases b <;> rfl
  simp only [LPData,Linear.cutData,H]

theorem rebuild_eq : rebuild (update hG x r) = prepare hG x r := by
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (Prod.ext ?_ rfl))
  · let zero : Point G.Edge := ⟨fun _ => 0,0⟩
    change ((Cuts.pairs (vertices G)).map (fun p => (LPData hG zero r p.1 p.2).1)).map
      (fun p => (p,queryCosts (update hG x r))) = (Cuts.pairs (vertices G)).map _
    rw [List.map_map]
    exact List.map_congr_left fun p _ => Prod.ext
      (constants_eq hG zero r p.1 p.2 x) (queryCosts_eq hG x r p.1 p.2)
  simp only [rebuild,update,frame,prepare,arcs]
  apply List.ext_getElem <;> simp [arc]

theorem separate_eq (hd : 1 ≤ G.edges.length) :
    separate (update hG x (root hG hd)) =
      ((oracle hG hd (solver hG)).sep x).map (mask G) := by
  rw [separate,rebuild_eq,select_eq]

end Poly.Matching.Batch
