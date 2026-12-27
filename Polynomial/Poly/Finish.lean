import GraphicTSP.Found.Input.PolyTime
import GraphicTSP.Found.PolyTime.Search
import GraphicTSP.Found.PolyTime.Euler
import GraphicTSP.Found.Sol.PolyTime
import GraphicTSP.PolyTime
import Gap.Ratio
import Poly.ReadMatrix

/-! # Deterministic selection, validation, and walk output
The machine checks parity and connectedness on the original graph,
adjoins a doubled spanning tree, takes the first minimum and traverses
it. It ignores the distribution and never queries LP or TSP values.
-/
namespace Poly
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Search GraphicTSP.Input
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Menu := List (List ℕ)
abbrev encMenu := encList (encList encUnary)
abbrev encStage := encPair encGraphInput encMenu

def options (G : MGraph) (xs : Menu) : Menu :=
  G.doubledTree :: xs.filter fun l => MGraph.isTourB (G,l)

def pick (G : MGraph) (xs : Menu) : List ℕ :=
  (argminBy List.sum (options G xs)).getD []

def finish (x : GraphInput × Menu) : List ℕ :=
  let G := mgraphOfInput x.1
  G.eulerWalk (pick G x.2)

theorem pick_time : ComputableInPolyTime (fun x : MGraph × Menu => pick x.1 x.2)
    (encPair encMGraph encMenu) (encList encUnary) := by
  have ho : ComputableInPolyTime (fun x : MGraph × Menu => options x.1 x.2)
      (encPair encMGraph encMenu) encMenu := by
    unfold options encMenu
    polytime
  have hk : ComputableInPolyTime (fun p : (MGraph × Menu) × List ℕ => p.2.sum)
      (encPair (encPair encMGraph encMenu) (encList encUnary)) encUnary :=
    Matching.sum' (snd _ _)
  have ha := argminBy' (key := fun (_ : MGraph × Menu) => fun l : List ℕ => l.sum)
    ho hk unary_lt
  exact optionGetDWithInput ha (const [])

theorem finish_time : ComputableInPolyTime finish encStage encVertexList := by
  have h := mgraphOfInput_polytime.comp (fst encGraphInput encMenu)
  exact eulerWalk_polytime_binary.comp (h.prod (pick_time.comp (h.prod (snd _ _))))

theorem finish_machine : RunsInPolyTime encStage encVertexList finish :=
  runsInPolyTime_of_computableInPolyTime finish_time

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem pick_spec {H : MGraph} (hw : H.WF) (hc : H.IsConnected) (ys : Menu) :
    H.IsTour (H.mult (pick H ys)) ∧
    ∀ l ∈ options H ys, (pick H ys).sum ≤ l.sum := by
  have hn : options H ys ≠ [] := by simp [options]
  obtain ⟨a,ha⟩ := exists_argminBy (key:=List.sum) hn
  have hp : pick H ys = a := by simp [pick,ha]
  rw [hp]
  refine ⟨?_,fun _ hb => argminBy_le ha hb⟩
  rcases List.mem_cons.mp (argminBy_mem ha) with he|he
  · rw [he]; exact MGraph.isTour_doubledTree hw hc
  exact (MGraph.isTourB_iff hw _).mp (List.mem_filter.mp he).2

theorem finish_spec (hn : 2 ≤ n) (hg : G.Connected) (ys : Menu) :
    IsTourOutput G (finish (graphInput G,ys)) ∧
    (finish (graphInput G,ys)).length ≤ 2*(n-1) ∧
    ∀ l ∈ ys, (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult l) →
      (finish (graphInput G,ys)).length ≤ l.sum := by
  let H := ofSimpleGraph G
  have hw : H.WF := wf_ofSimpleGraph G
  have hc : H.IsConnected := (isSimpleConn_ofSimpleGraph hn hg).2.1
  have hn' : 2 ≤ H.card := by simpa only [H,card_ofSimpleGraph] using hn
  obtain ⟨hp,hmin⟩ := pick_spec hw hc ys
  have he : finish (graphInput G,ys) = H.eulerWalk (pick H ys) := by
    simp only [finish, mgraphOfInput_graphInput,H]
  rw [he,isTourOutput_iff_isTourWalk G,MGraph.length_eulerWalk hw hn' hp]
  refine ⟨MGraph.isTourWalk_eulerWalk hw hn' hp,?_,?_⟩
  · have htree : H.doubledTree.sum = 2*(n-1) := by
      have ht := MGraph.size_doubledTree hw hc
      have hlist : List.ofFn (H.mult H.doubledTree) = H.doubledTree := by
        refine List.ext_getElem (by simp) fun i _ h₂ => ?_
        rw [List.getElem_ofFn]
        simp [MGraph.mult,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₂]
      rw [← hlist, List.sum_ofFn]
      simpa only [H,card_ofSimpleGraph,MGraph.size] using ht
    exact (MGraph.size_mult_le _).trans ((hmin _ List.mem_cons_self).trans_eq htree)
  · intro l hl h
    exact (MGraph.size_mult_le _).trans (hmin l (List.mem_cons_of_mem _
      (List.mem_filter.mpr ⟨hl,(MGraph.isTourB_iff hw l).mpr h⟩)))

/-- Exact target, with the binary graph input and vertex-list output
of the BSS challenge and with the LP value from the gap theorem. -/
def Solves (f : GraphInput → List ℕ) : Prop :=
  RunsInPolyTime encGraphInput encVertexList f ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
      IsTourOutput G (f (graphInput G)) ∧
      ((f (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋

def fromMenu (f : GraphInput → Menu) (g : GraphInput) : List ℕ := finish (g,f g)

theorem fromMenu_time {f : GraphInput → Menu}
    (hf : ComputableInPolyTime f encGraphInput encMenu) :
    RunsInPolyTime encGraphInput encVertexList (fromMenu f) :=
  runsInPolyTime_of_computableInPolyTime (finish_time.comp (id'.prod hf))

theorem high_lp (hn : 4 ≤ n) (hg : G.Connected)
    (hl : 3*(n:ℝ) ≤ 2*Gap.LP G + 1) (ys : Menu) :
    ((finish (graphInput G,ys)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  have hu := (finish_spec (by omega) hg ys).2.1
  have h : (↑(finish (graphInput G,ys)).length : ℝ) + 2 ≤ 2 * n := by
    exact_mod_cast (show (finish (graphInput G,ys)).length + 2 ≤ 2*n by omega)
  rw [Int.le_floor]
  push_cast
  linarith

theorem large_instance_solver :
    RunsInPolyTime encGraphInput encVertexList (fromMenu (fun _ => [])) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
    3*(n:ℝ) ≤ 2*Gap.LP G + 1 →
    IsTourOutput G (fromMenu (fun _ => []) (graphInput G)) ∧
    ((fromMenu (fun _ => []) (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  refine ⟨fromMenu_time (const []), ?_⟩
  intro n G hn hg h
  exact ⟨(finish_spec (by omega) hg []).1,high_lp hn hg h []⟩

end Poly
