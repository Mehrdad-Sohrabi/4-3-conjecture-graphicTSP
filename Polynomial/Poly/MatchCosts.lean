import Poly.MatchEncoded
import GraphicTSP.Found.Matching.Bin
import PaperLib.Optimization.LinearProgramming.EllipsoidComplexity

/-! # Polynomial query sizes on actual labelled graphs -/
namespace Poly.Matching.Graph
open GraphicTSP GraphicTSP.Matching Turing.MultiTapeTM Cslib.Complexity
open PaperLib.Optimization.EllipsoidLP
variable {G : MGraph} (hG : G.WF) (hd : 1 ≤ G.edges.length)

def gridLimit (D d : ℕ) := D * (d+1)^(d+1)

def priceBits (D d n : ℕ) :=
  1 + (D.size + (d+1).size * (d+1)) * (d+1) + (n+1).size

def encodedBound (D d n : ℕ) :=
  let cols := n + (d+n)
  let rows := 2 + (d+n)*2 + cols*2
  cutBits rows cols (priceBits D d n)

def LPData (hG : G.WF) (x : Point G.Edge) (r s t : Vertex G) :=
  Linear.cutData (rowIndex hG) (colIndex hG) (Cuts.leftEnd (left hG))
    (Cuts.rightEnd (right hG) r) (Cuts.perturbed (Vertex G) x) s t

theorem LP_data_size {x : Point G.Edge} {D : ℕ}
    (hx : Small (gridLimit D G.edges.length) x) (r s t : Vertex G) :
    (Poly.Face.optimizationInput (LPData hG x r s t)).length ≤
      encodedBound D G.edges.length G.verts.length := by
  have hh := Linear.cut_size (rowIndex hG) (colIndex hG) (left hG) (right hG) hx r s t
  have hv : Fintype.card (Vertex G) = G.verts.length := by
    rw [Fintype.card_coe,List.toFinset_card_of_nodup hG.nodup]
  have he : Fintype.card G.Edge = G.edges.length := Fintype.card_fin _
  rw [he,hv,row_size,col_size] at hh
  refine hh.trans ?_
  unfold encodedBound priceBits cutBits gridLimit
  dsimp only
  gcongr
  exact product_size D _ _

theorem blossom_data_size {w : G.Edge → ℕ} (hw : ∀ e, w e ≤ G.edges.length + 1) :
    (encWeighted (G,List.ofFn w)).length ≤
      2 * (encMGraph G).length + 1 + G.edges.length * (2*(G.edges.length+1)+1) := by
  rw [encWeighted_eq,length_encPair]
  apply Nat.add_le_add_left
  have hh (m) (hm : m ∈ List.ofFn w) : (encUnary m).length ≤ G.edges.length+1 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    simpa using hw i
  simpa only [List.length_ofFn] using length_encList_le encUnary _ hh

theorem blossom_machine :
    ComputableInPolyTime edmondsAlg encWeighted encBoolList :=
  edmondsAlg_isCertPMAlgBin.toIsCertPMAlg.1

theorem cut_machine : ComputableInPolyTime
    (fun p : (ℕ × List LinearInequality) × List ℤ => lpMinimize p.1.1 p.1.2 p.2)
    Poly.Face.optimizationInput (encOption (encList encRat)) :=
  computableInPolyTime_lpMinimize

theorem calls_bounded (solve : LPSolver G) (h : Linear.Exact solve)
    {x : Point G.Edge} {D : ℕ} (hx : Feasible (H hG) x) (hp : x.mass = 1) (hs : Scaled D x)
    (P : Oracle G.Edge)
    (hw : ∀ w, (∀ e, w e ≤ G.edges.length+1) → blossom G w = P.solve w)
    (hc : ∀ y, Small (gridLimit D G.edges.length) y →
      (oracle hG hd solve).sep y = P.sep y) :
    algorithm hG hd solve x D = decompose P x D := by
  have he : Fintype.card G.Edge = G.edges.length := Fintype.card_fin _
  have ho := oracle_ok hG hd solve h hx (by rw [hp];norm_num)
  exact decompose_agree ho (by rw [he];exact hd) hx hp.le hs
    (by rw [he];exact ⟨fun w h => hw w (by rwa [he] at h),hc⟩)

end Poly.Matching.Graph
