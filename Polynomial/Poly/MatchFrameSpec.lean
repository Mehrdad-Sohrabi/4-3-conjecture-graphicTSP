import Poly.MatchRows

/-! # The setup table constructed directly from the graph -/
namespace Poly.Matching.Compiler
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity Poly.Face Poly.Face.Raw Batch
open Graph Finset
variable {G : MGraph} (hG : G.WF) (r s t : Vertex G)

def payload (k : Key) : Bool × ℕ :=
  if k.1 then (if k.2.1 then (false,1) else (true,k.2.2)) else (false,0)

theorem instructions : (names G).map payload = recipe hG := by
  rw [names_eq hG,enum,List.map_ofFn,recipe]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply]
  rcases (colIndex hG).atIndex i with v|(e|v) <;> rfl

theorem vertices_list (G : MGraph) : (vertices G).map Subtype.val = G.verts := by
  simp [vertices,Function.comp_def]

def namesOf (p : Vertex G × Vertex G) := (p.1.val,p.2.val)

theorem pairs_eq (G : MGraph) :
    apart G.verts = (Cuts.pairs (vertices G)).map namesOf := by
  have h : G.verts.flatMap (fun i => G.verts.map (fun j => (i,j))) =
      ((vertices G).product (vertices G)).map namesOf := by
    rw [← vertices_list G]
    simp only [List.flatMap_map,List.map_map,List.product,List.map_flatMap,Function.comp_def]
    rfl
  rw [apart,h,List.filter_map,Cuts.pairs]
  simp only [namesOf,Function.comp_def,ne_eq,Subtype.val_injective.eq_iff]

theorem byName_eq : byName G r.val = frame hG r := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ (coord_eq hG r).symm) ?_)
    (Prod.ext ?_ (Prod.ext ?_ (instructions hG)))
  · change G.verts.map (fun u => G.verts.idxOf u) = Batch.order hG
    rw [← vertex_enum hG (fun i => G.verts.idxOf i)]
    simp only [Batch.order,enum,coord_eq]
  · change (apart G.verts).map (fun p => system G r.val p.1 p.2) = _
    rw [pairs_eq,List.map_map]
    exact List.map_congr_left (fun p _ => system_eq hG r p.1 p.2)
  · change G.verts.map (fun u => decide (u = r.val)) = mark hG {r}
    rw [← vertex_enum hG (fun u => decide (u = r.val))]
    simp only [enum,mark,mem_singleton,Subtype.val_injective.eq_iff]
  change (List.range G.edges.length).map (fun i =>
    (G.verts.idxOf (G.endsN i).1,G.verts.idxOf (G.endsN i).2)) = _
  rw [tabulate]
  apply congrArg List.ofFn
  funext i
  have hh : G.endsN i.val = G.ends i := by simp [MGraph.endsN,MGraph.ends,List.getD]
  rw [hh]
  exact Prod.ext (slots hG (left hG i)) (slots hG (right hG i))

theorem compile_eq (hd : 1 ≤ G.edges.length) :
    compile G = frame hG (root hG hd) := by
  have h : G.endsN 0 = G.ends ⟨0,hd⟩ := by 
    rw [MGraph.endsN,List.getD_eq_getElem _ _ hd]
    rfl
  rw [compile,h]
  exact byName_eq hG (root hG hd)

end Poly.Matching.Compiler
