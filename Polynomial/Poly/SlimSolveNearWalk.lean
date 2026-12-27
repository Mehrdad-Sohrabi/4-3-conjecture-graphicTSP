import Poly.SlimSolveNearLocal

/-! # Combining the global and blockwise bounded searches -/
namespace Poly.Slim.Near
open GraphicTSP GraphicTSP.MGraph GraphicTSP.Input GraphicTSP.PolyTime Poly.Block
open Turing.MultiTapeTM ComputableInPolyTime

def runBlock (k e : ℕ) : Routine := fun p =>
  if p.2.2.2.length ≤ max 9 e then exactBlock (max 9 e) p else roundBlock k p

theorem runBlock_time (k e : ℕ) :
    ComputableInPolyTime (runBlock k e) encCall (encList encUnary) := by
  have hl : ComputableInPolyTime (fun p : Call => p.2.2.2.length) encCall encUnary := by
    unfold encCall encEntry
    polytime
  exact ComputableInPolyTime.ite_decide
    (unary_le' hl (const _)) (exact_time _) (round_time k)

def candidates (k e : ℕ) (g : GraphInput) : Menu :=
  select k g :: Block.supply (runBlock k e) g

def walk (k e : ℕ) := fromMenu (candidates k e)

theorem walk_machine (k e : ℕ) :
    RunsInPolyTime encGraphInput encVertexList (walk k e) :=
  fromMenu_time (cons' (select_time k) (supply_time (runBlock_time k e)))

variable {n k e : ℕ} {G : SimpleGraph (Fin n)}

def Local (k e : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ b ∈ blocks (ofSimpleGraph G,0), ∀ L : Chart G b, 4 ≤ b.2.1.length →
    b.2.2.length ≤ e ∨ Eligible k L.labelled

theorem local_of_supported (k : ℕ) (h : Supported G e) : Local k e G := by
  intro b hb L hn
  rcases h b hb hn with h|h
  · exact .inl h
  rw [L.relabel_eq] at h
  exact .inr (.inl h)

theorem priced (hn : 4 ≤ n) (hc : G.Connected) (h : Local k e G) :
    let H := ofSimpleGraph G
    let l := batch (runBlock k e) H
    H.IsTour (H.mult l) ∧ 3 * (l.sum : ℝ) + 4 ≤ 4 * Gap.LP G := by
  let H := ofSimpleGraph G
  let bs := blocks (H,0)
  let f := runBlock k e
  have hw : H.WF := wf_ofSimpleGraph G
  have hc' := (isSimpleConn_ofSimpleGraph (by omega) hc).2.1
  have hr : 0 ∈ H.verts := List.mem_range.mpr (by omega : 0 < n)
  have hb : BlocksOK H 0 bs := isBlocksAlg_blocks.2 H 0 hw hc' hr
  have hn' : 4 ≤ H.card := by simpa [H,card_ofSimpleGraph] using hn
  have hh : 2 ≤ Fintype.card (Fin n) := by simp;omega
  obtain ⟨x,hx,he⟩ := Gap.LP_attained ((Gap.feasible_iff_connected hh).mpr hc)
  have ht (b : Entry) (hm : b ∈ bs) : Good H b (f (H,b)) (weights G x) := by
    have hloc := projection hx hb hm
    have L := chart hb hm
    by_cases hm' : b.2.2.length ≤ max 9 e
    · rw [show f = runBlock k e from rfl,runBlock,ite_eq_left hm']
      exact bounded_entry blockBound hb hm hm' hloc
    rw [show f = runBlock k e from rfl,runBlock,ite_eq_right hm']
    have hl : 4 ≤ b.2.1.length := by
      by_contra! hlt
      exact hm' ((Block.small L hlt).trans (le_max_left _ _))
    have hd := (h b hm L hl).resolve_left fun hk => hm' (hk.trans (le_max_right _ _))
    exact round_good L (hb.1 b hm).2.2.2.2.2 hl hd hloc
  have hp := combine_bound (f:=f) (H:=H) (bs:=bs) (w:=weights G x)
    (fun b hm => (ht b hm).2)
  rw [(hb.2.1.map (weights G x)).sum_eq,global_cost hx,he,← length_group] at hp
  refine ⟨combine_tour hc' hb (fun b hm => (ht b hm).1),?_⟩
  change 3 * ((group f H bs).sum : ℝ) + 4 ≤ _
  linarith [saves hn' hb]

def Covered (k e : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  Local k e G ∨ Found k (ofSimpleGraph G) (Support.indices (graphInput G)) (Gap.LP G) ∨
    3*(n:ℝ) ≤ 2*Gap.LP G + 1

theorem walk_spec (hn : 4 ≤ n) (hc : G.Connected) (h : Covered k e G) :
    IsTourOutput G (walk k e (graphInput G)) ∧
    ((walk k e (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  have hf := finish_spec (by omega : 2 ≤ n) hc (candidates k e (graphInput G))
  have hm : ∃ l ∈ candidates k e (graphInput G),
      (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult l) ∧
      3 * (l.sum : ℝ) + 4 ≤ 4 * Gap.LP G := by
    rcases h with h|h|h
    · exact ⟨batch (runBlock k e) (ofSimpleGraph G),
        by simp [candidates,supply,mgraphOfInput_graphInput],priced hn hc h⟩
    · exact ⟨_,List.mem_cons_self,select_near hn hc h⟩
    exact ⟨_,List.mem_cons_self,select_tree hn hc h⟩
  obtain ⟨l,hl,ht,hp⟩ := hm
  have hlen : ((walk k e (graphInput G)).length : ℝ) ≤ l.sum := Nat.cast_le.mpr (hf.2.2 _ hl ht)
  refine ⟨hf.1,?_⟩
  rw [Int.le_floor]
  push_cast
  linarith

theorem solver (k e : ℕ) :
    RunsInPolyTime encGraphInput encVertexList (walk k e) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected → Covered k e G →
      IsTourOutput G (walk k e (graphInput G)) ∧
      ((walk k e (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ :=
  ⟨walk_machine k e,fun _ hn hc h => walk_spec hn hc h⟩

end Poly.Slim.Near
