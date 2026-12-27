import GraphicTSP.Found.Matching.TruncPolyTime
import Poly.TrimGrid
import Poly.RelabelMatrix
import Poly.CutIdentity

/-! # Computing the positive support of the capped optimum

The first matrix returned by the sparse solver is read exactly. Edge
positions refer to the original graph and occur in the same order as
the filtered edge list.
-/

namespace Poly.Support
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Face.Raw

def positive (Q : Grid) (e : ℕ × ℕ) := decide (0 < Trim.entry Q e.1 e.2)

def retain (H : MGraph) (Q : Grid) : MGraph :=
  ⟨H.verts,H.edges.filter (positive Q)⟩

def locate (H : MGraph) (Q : Grid) :=
  (List.range H.edges.length).filter (positive Q ∘ H.endsN)

def graph (g : GraphInput) := retain (mgraphOfInput g) (Sparse.matrices g).1

def indices (g : GraphInput) := locate (mgraphOfInput g) (Sparse.matrices g).1

theorem positive_time : ComputableInPolyTime
    (fun q : Grid × ℕ × ℕ => positive q.1 q.2)
    (encPair encGrid (encPair encUnary encUnary)) encBool := by
  unfold positive
  fun_prop

theorem retain_time : ComputableInPolyTime (fun q : MGraph × Grid => retain q.1 q.2)
    (encPair encMGraph encGrid) encMGraph := by
  have h := fst encMGraph encGrid
  have hi := positive_time.comp (g:=fun p : (MGraph × Grid) × ℕ × ℕ => (p.1.2,p.2))
    ((fst (encPair encMGraph encGrid) _).snd'.prod (snd _ _))
  exact GraphicTSP.Matching.mk' (GraphicTSP.Matching.verts' h)
    (filterWithInput (test:=fun (q : MGraph × Grid) => positive q.2)
      (GraphicTSP.Matching.edges' h) hi)

theorem locate_time : ComputableInPolyTime (fun q : MGraph × Grid => locate q.1 q.2)
    (encPair encMGraph encGrid) (encList encUnary) := by
  have hs : ComputableInPolyTime (fun q : MGraph × Grid => List.range q.1.edges.length)
      (encPair encMGraph encGrid) (encList encUnary) := by polytime
  have h := fst (encPair encMGraph encGrid) encUnary
  have hi := positive_time.comp (g:=fun p : (MGraph × Grid) × ℕ => (p.1.2,p.1.1.endsN p.2))
    (h.snd'.prod (endsN' h.fst' (snd _ _)))
  exact filterWithInput (test:=fun (q : MGraph × Grid) => positive q.2 ∘ q.1.endsN) hs hi

theorem graph_time : ComputableInPolyTime graph encGraphInput encMGraph :=
  retain_time.comp (g:=fun x => (mgraphOfInput x,(Sparse.matrices x).1))
    (mgraphOfInput_polytime.prod Sparse.matrices_time.fst')

theorem indices_time : ComputableInPolyTime indices encGraphInput (encList encUnary) :=
  locate_time.comp (g:=fun x => (mgraphOfInput x,(Sparse.matrices x).1))
    (mgraphOfInput_polytime.prod Sparse.matrices_time.fst')

theorem instance_graph_time : ComputableInPolyTime
    (fun q : Block.Matrix.Instance => graph q.1) Block.Matrix.encInstance encMGraph :=
  graph_time.comp (fst _ _)

theorem instance_indices_time : ComputableInPolyTime
    (fun q : Block.Matrix.Instance => indices q.1) Block.Matrix.encInstance (encList encUnary) :=
  indices_time.comp (fst _ _)

theorem graph_machine : RunsInPolyTime encGraphInput encMGraph graph :=
  runsInPolyTime_of_computableInPolyTime graph_time

theorem indices_machine : RunsInPolyTime encGraphInput (encList encUnary) indices :=
  runsInPolyTime_of_computableInPolyTime indices_time

variable {n : ℕ}

theorem graph_eq (G : SimpleGraph (Fin n)) :
    graph (graphInput G) = retain (ofSimpleGraph G) (Sparse.matrices (graphInput G)).1 := by
  rw [graph,mgraphOfInput_graphInput]

theorem verts (G : SimpleGraph (Fin n)) : (graph (graphInput G)).verts = List.range n := by
  rw [graph_eq]
  rfl

theorem trace (G : SimpleGraph (Fin n)) :
    (graph (graphInput G)).edges.Sublist (ofSimpleGraph G).edges ∧
    (indices (graphInput G)).Sublist (List.range (ofSimpleGraph G).edges.length) ∧
    (indices (graphInput G)).map (ofSimpleGraph G).endsN = (graph (graphInput G)).edges := by
  rw [graph_eq,indices,mgraphOfInput_graphInput]
  refine ⟨List.filter_sublist,List.filter_sublist,?_⟩
  have h : (List.range (ofSimpleGraph G).edges.length).map (ofSimpleGraph G).endsN =
      (ofSimpleGraph G).edges := Cut.ids_ends _
  unfold retain locate
  dsimp only
  rw [← List.filter_map,h]

end Poly.Support
