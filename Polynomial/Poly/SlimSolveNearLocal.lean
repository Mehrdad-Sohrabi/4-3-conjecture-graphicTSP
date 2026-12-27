import Poly.SlimSolveNearCost

/-! # Local recovery when only a bounded number of edges need changing -/
namespace Poly.Slim.Near
open GraphicTSP GraphicTSP.MGraph GraphicTSP.Input GraphicTSP.PolyTime Poly.Block
open Turing.MultiTapeTM ComputableInPolyTime

variable {n k : ℕ} {G : SimpleGraph (Fin n)}

theorem select_tree (hn : 4 ≤ n) (hc : G.Connected)
    (hh : 3*(n:ℝ) ≤ 2*Gap.LP G + 1) :
    (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult (select k (graphInput G))) ∧
    3 * ((select k (graphInput G)).sum : ℝ) + 4 ≤ 4 * Gap.LP G := by
  let H := ofSimpleGraph G
  have hw := wf_ofSimpleGraph G
  have hd := (isSimpleConn_ofSimpleGraph (by omega) hc).2.1
  have he : H.doubledTree.sum = 2*(n-1) := by
    have hlist : List.ofFn (H.mult H.doubledTree) = H.doubledTree := by
      refine List.ext_getElem (by simp) fun i _ hi => ?_
      rw [List.getElem_ofFn]
      simp [MGraph.mult,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    rw [← hlist,List.sum_ofFn]
    simpa only [H,card_ofSimpleGraph,MGraph.size] using MGraph.size_doubledTree hw hd
  obtain ⟨ht,hmin⟩ := pick_spec hw hd (menu k (graphInput G))
  rw [select,mgraphOfInput_graphInput]
  refine ⟨ht,?_⟩
  have hb := (hmin H.doubledTree List.mem_cons_self).trans_eq he
  have h : ((pick (ofSimpleGraph G) (menu k (graphInput G))).sum : ℝ) + 2 ≤ 2 * n := by
    exact_mod_cast (show (pick (ofSimpleGraph G) (menu k (graphInput G))).sum + 2 ≤ 2 * n by omega)
  linarith

def Eligible (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  LowDegree (Support.graph (graphInput G)) ∨
  Found k (ofSimpleGraph G) (Support.indices (graphInput G)) (Gap.LP G) ∨
  3*(n:ℝ) ≤ 2*Gap.LP G + 1

theorem select_spec (hg : Gap.TwoConnected G) (hn : 4 ≤ n) (h : Eligible k G) :
    (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult (select k (graphInput G))) ∧
    3 * ((select k (graphInput G)).sum : ℝ) + 4 ≤ 4 * Gap.LP G := by
  have hc := hg.connected (by simp;omega)
  rcases h with h|h|h
  · obtain ⟨ht,hs⟩ := chosen_spec hg hn h
    obtain ⟨hv,he⟩ := select_min hn hc (k:=k) List.mem_cons_self ht
    exact ⟨hv,by linarith⟩
  · exact select_near hn hc h
  exact select_tree hn hc h

def convert (k : ℕ) (g : GraphInput) : Trim.Rows := Repair.mat (mgraphOfInput g) (select k g)

theorem convert_time (k : ℕ) : ComputableInPolyTime (convert k) encGraphInput Trim.ER :=
  Repair.mat_time.comp (g:=fun g => (mgraphOfInput g,select k g))
    (mgraphOfInput_polytime.prod (select_time k))

theorem convert_spec (hg : Gap.TwoConnected G) (hn : 4 ≤ n) (h : Eligible k G) :
    Gap.Tour G (tourMatrix n (convert k (graphInput G))) ∧
    3 * Gap.length (tourMatrix n (convert k (graphInput G))) + 4 ≤ 4 * Gap.LP G := by
  obtain ⟨ht,hs⟩ := select_spec hg hn h
  rw [convert,mgraphOfInput_graphInput,Repair.mat_eq]
  refine ⟨Repair.unpack_tour ht,?_⟩
  rw [Repair.unpack_cost]
  have hsum : ((ofSimpleGraph G).size ((ofSimpleGraph G).mult (select k (graphInput G))) : ℝ) ≤
      ((select k (graphInput G)).sum : ℝ) := by exact_mod_cast MGraph.size_mult_le _
  linarith

def roundBlock (k : ℕ) (p : Call) : List ℕ :=
  globalWrite (p,convert k (relabel p))

theorem round_time (k : ℕ) : ComputableInPolyTime (roundBlock k) encCall (encList encUnary) :=
  globalWrite_time.comp (g:=fun p => (p,convert k (relabel p)))
    (id'.prod ((convert_time k).comp relabel_time))

theorem round_good {b : Entry} (L : Chart G b)
    (hs : ((ofSimpleGraph G).sub b.2.1 b.2.2).Nonsep)
    (hn : 4 ≤ b.2.1.length) (he : Eligible k L.labelled)
    {w : ℕ → ℝ} (hw : LocalLP (ofSimpleGraph G) b w) :
    Good (ofSimpleGraph G) b (roundBlock k (ofSimpleGraph G,b)) w := by
  obtain ⟨ht,hs'⟩ := convert_spec (L.two hs hn) hn he
  obtain ⟨hr,he'⟩ := L.write_spec ht
  rw [roundBlock,L.relabel_eq]
  refine ⟨hr,?_⟩
  rw [InBudget,save,ite_eq_left hn,he']
  exact hs'.trans (mul_le_mul_of_nonneg_left (L.lp_bound hw) (by norm_num))

end Poly.Slim.Near
