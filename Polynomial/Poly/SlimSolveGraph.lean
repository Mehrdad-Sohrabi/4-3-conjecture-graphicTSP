import Poly.SuppressTour
import Poly.Support
import Poly.SlimSimple
import Poly.FamilyEdges
import Poly.ParityWrite

/-! # Applying the subcubic solver to the positive LP support

The computed multiplicities are copied into the corresponding original
edge positions. All omitted edges receive multiplicity zero.
-/
namespace Poly.Slim
open GraphicTSP GraphicTSP.MGraph GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime

def LowDegree (G : MGraph) := ∀ v ∈ G.verts, G.deg v ≤ 3

theorem support_price {H : MGraph} {x : H.Edge → ℝ}
    (d : Data H x) (w : H.IsSimple) (hd : LowDegree H) (hn : 4 ≤ H.card)
    (hmin : (H.card : ℝ) ≤ ∑ e, x e) :
    H.IsTour (H.mult (Suppress.best H)) ∧
      3 * ((Suppress.best H).sum : ℝ) + 4 ≤ 4 * (∑ e, x e) := by
  have hb := Support.bridgeless w.1 d
  obtain ⟨ht,small,big⟩ := Suppress.estimate w.1 hb hd hn
  refine ⟨ht,?_⟩
  by_cases hlow : (∑ e, x e) < (H.card : ℝ) + 1/2
  · have hr : 3 * ((Suppress.best H).sum : ℝ) + 4 ≤ 4 * (H.card : ℝ) := by
      by_cases he : ∃ v ∈ H.verts, H.deg v = 3
      · have h := simple d w (Suppress.cubic_core w.1 hb hd he) hlow
        exact_mod_cast big (.inl h)
      exact_mod_cast big (.inr he)
    linarith
  have hr : 3 * ((Suppress.best H).sum : ℝ) + 2 ≤ 4 * (H.card : ℝ) := by
    exact_mod_cast small
  linarith

def chosen (g : GraphInput) : List ℕ :=
  Block.Family.write (mgraphOfInput g) (Support.indices g) (Suppress.best (Support.graph g))

def matrix (g : GraphInput) : Trim.Rows := Repair.mat (mgraphOfInput g) (chosen g)

theorem chosen_time : ComputableInPolyTime chosen encGraphInput (encList encUnary) := by
  have hw : ComputableInPolyTime
      (fun p : (MGraph × List ℕ) × List ℕ => Block.Family.write p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph (encList encUnary)) (encList encUnary)) (encList encUnary) := by
    unfold Block.Family.write
    polytime
  exact hw.comp (g:=fun g => ((mgraphOfInput g,Support.indices g),Suppress.best (Support.graph g)))
    ((mgraphOfInput_polytime.prod Support.indices_time).prod
      (Suppress.best_time.comp Support.graph_time))

theorem matrix_time : ComputableInPolyTime matrix encGraphInput Trim.ER :=
  Repair.mat_time.comp (g:=fun g => (mgraphOfInput g,chosen g))
    (mgraphOfInput_polytime.prod chosen_time)

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem chosen_spec (hg : Gap.TwoConnected G) (hn : 4 ≤ n)
    (hd : LowDegree (Support.graph (graphInput G))) :
    (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult (chosen (graphInput G))) ∧
    3 * ((chosen (graphInput G)).sum : ℝ) + 4 ≤ 4 * Gap.LP G := by
  let H := Support.graph (graphInput G)
  obtain ⟨hv,_,hw,_,x,hx,he⟩ := Support.spec hg hn
  have hv' : H.card = n := by rw [MGraph.card,show H.verts = _ from hv,List.length_range]
  have hh : 2 ≤ Fintype.card (Fin n) := by simp;omega
  have hmin := Gap.card_le_LP hh
    ((Gap.feasible_iff_connected hh).mpr (hg.connected (by simp;omega)))
  rw [Fintype.card_fin] at hmin
  have lo : (H.card : ℝ) ≤ ∑ e, x e := by rw [hv',he];exact hmin
  obtain ⟨ht,hs⟩ := support_price hx hw hd (show 4 ≤ H.card by omega) lo
  have hi := (Support.trace G).2
  have hf : (ofSimpleGraph G).sub (ofSimpleGraph G).verts (Support.indices (graphInput G)) = H := by
    change MGraph.mk (List.range n) ((Support.indices (graphInput G)).map (ofSimpleGraph G).endsN) = H
    rw [hi.2,← hv]
  have ht' := Block.Family.write_ok (l:=Suppress.best H) hi.1 (by rw [hf]; exact ht)
  rw [chosen,mgraphOfInput_graphInput]
  refine ⟨ht'.1,?_⟩
  rw [he] at hs
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht'.2)
    (by norm_num : (0:ℝ) ≤ 3)) 4).trans hs

theorem matrix_spec (hg : Gap.TwoConnected G) (hn : 4 ≤ n)
    (hd : LowDegree (Support.graph (graphInput G))) :
    Gap.Tour G (Block.tourMatrix n (matrix (graphInput G))) ∧
    3 * Gap.length (Block.tourMatrix n (matrix (graphInput G))) + 4 ≤ 4 * Gap.LP G := by
  obtain ⟨ht,hs⟩ := chosen_spec hg hn hd
  rw [matrix,mgraphOfInput_graphInput,Repair.mat_eq]
  refine ⟨Repair.unpack_tour ht,?_⟩
  rw [Repair.unpack_cost]
  have hsum : ((ofSimpleGraph G).size ((ofSimpleGraph G).mult (chosen (graphInput G))) : ℝ) ≤
      ((chosen (graphInput G)).sum : ℝ) := by exact_mod_cast MGraph.size_mult_le _
  linarith

end Poly.Slim
