import Poly.SupportData

/-! # Certified polynomial-time extraction of the optimal LP support

The input is a labelled simple graph. The program retains the positive
coordinates of a capped optimum. Each retained edge belongs to a tight
cut and all retained edges occur in the original order.
-/

namespace Poly.Support
open GraphicTSP GraphicTSP.Input Gap Finset Face.Raw
variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem spec (hg : TwoConnected G) (hn : 4 ≤ n) :
    let H := graph (graphInput G)
    H.verts = List.range n ∧ H.edges.Sublist (ofSimpleGraph G).edges ∧
    H.IsSimple ∧ H.IsBridgeless ∧ ∃ x : H.Edge → ℝ, Slim.Data H x ∧ ∑ e, x e = LP G := by
  let Q := (Sparse.matrices (graphInput G)).1
  let H := graph (graphInput G)
  have he : H = retain (ofSimpleGraph G) Q := graph_eq G
  have hv : H.verts = List.range n := verts G
  have hh := isSimpleConn_ofSimpleGraph (show 2 ≤ n by omega) (hg.connected (by simp; omega))
  have hs : H.IsSimple := he.symm ▸ simple_retain hh.1 Q
  obtain ⟨hx,hc,ho,_⟩ := Sparse.matrices_correct hg hn
  have hu := enumerate (G:=G) (Q:=Q) hx hs.1 hv he
  have hd := data (x:=Trim.readGrid n Q) hx hc ho hu
  exact ⟨hv,(trace G).1,hs,bridgeless hs.1 hd,_,hd,(hu.total hx).trans ho⟩

theorem minimal (hg : TwoConnected G) (hn : 4 ≤ n) :
    let H := graph (graphInput G)
    ∃ x : H.Edge → ℝ, Slim.Data H x ∧ ∀ y, Feasible G y → ∑ e, x e ≤ cost y := by
  obtain ⟨_,_,_,_,x,hx,he⟩ := spec hg hn
  exact ⟨x,hx,fun _ hy => he.le.trans hy.LP_le⟩

theorem strong_support (hg : TwoConnected G) (hn : 4 ≤ n) :
    Cut.Strong (graph (graphInput G)) 2 := by
  obtain ⟨_,_,_,_,_,hx,_⟩ := spec hg hn
  exact strong hx

end Poly.Support
