import Poly.Residual

/-! # Choosing a different certified method on each block

A fixed edge bound can be used for exact search even when the whole
input and its other blocks are arbitrarily large. Larger blocks can use
either the subcubic search or the supplied generator. Their analyses
need only apply to the individual labelled block in question. -/
namespace Poly.Residual
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Poly.Block Poly.Block.Matrix Poly.Repair

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} {f : Generator}

def routine (k : ℕ) (f : Generator) : Routine := fun p =>
  if p.2.2.2.length ≤ max 9 k then exactBlock (max 9 k) p else Matrix.select (both k f) p

theorem routine_time (k : ℕ) (hf : ComputableInPolyTime f encInstance encMasks) :
    ComputableInPolyTime (routine k f) encCall (encList encUnary) := by
  have hl : ComputableInPolyTime (fun p : Call => p.2.2.2.length) encCall encUnary := by
    unfold encCall encEntry
    polytime
  exact ComputableInPolyTime.ite_decide (unary_le' hl (const _)) (exact_time _)
    (Matrix.select_time (both_time k hf))

def solve (k : ℕ) (f : Generator) := tour (routine k f)

theorem machine (k : ℕ) (hf : ComputableInPolyTime f encInstance encMasks) :
    RunsInPolyTime encGraphInput encVertexList (solve k f) :=
  tour_machine (routine_time k hf)

/-- Only the actual computed record is relevant to this instance. -/
def Mixed (k : ℕ) (f : Generator) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ b ∈ blocks (ofSimpleGraph G,0), ∀ L : Chart G b, 4 ≤ b.2.1.length →
    b.2.2.length ≤ k ∨ Covered k L.labelled ∨
      (∀ C : Gap.Cover L.labelled, Trim.Recorded (localCover (ofSimpleGraph G,b)) C →
        Bounds C (f (graphInput L.labelled,localCover (ofSimpleGraph G,b))))

theorem local_good (hn : 4 ≤ n) (hc : G.Connected) (h : Mixed k f G)
    (hm : b ∈ blocks (ofSimpleGraph G,0)) {w : ℕ → ℝ} (hw : LocalLP (ofSimpleGraph G) b w) :
    Good (ofSimpleGraph G) b (routine k f (ofSimpleGraph G,b)) w := by
  have hr : 0 ∈ (ofSimpleGraph G).verts := List.mem_range.mpr (by omega : 0 < n)
  have hs := isSimpleConn_ofSimpleGraph (by omega) hc
  have hb := isBlocksAlg_blocks.2 _ _ hs.1.1 hs.2.1 hr
  have L := chart hb hm
  by_cases he : b.2.2.length ≤ max 9 k
  · rw [routine,ite_eq_left he]
    exact bounded_entry blockBound hb hm he hw
  rw [routine,ite_eq_right he]
  have hl : 4 ≤ b.2.1.length := by
    by_contra! hlt
    exact he ((Block.small L hlt).trans (le_max_left _ _))
  have hd := (h b hm L hl).resolve_left fun hk => he (hk.trans (le_max_right _ _))
  exact best_of_blocks L hd (hb.1 b hm).2.2.2.2.2 hl hw

theorem solve_spec (hn : 4 ≤ n) (hc : G.Connected)
    (h : 3*(n:ℝ) ≤ 2*Gap.LP G + 1 ∨ Mixed k f G) :
    IsTourOutput G (solve k f (graphInput G)) ∧
    ((solve k f (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  rcases h with h|h
  · exact ⟨(finish_spec (by omega) hc _).1,high_lp hn hc h _⟩
  exact batch_bound _ hn hc (fun _ hm _ hw => local_good hn hc h hm hw)

theorem mixed_solver (k : ℕ) (hf : ComputableInPolyTime f encInstance encMasks) :
    RunsInPolyTime encGraphInput encVertexList (solve k f) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
      3*(n:ℝ) ≤ 2*Gap.LP G + 1 ∨ Mixed k f G →
      IsTourOutput G (solve k f (graphInput G)) ∧
      ((solve k f (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ :=
  ⟨machine k hf,fun _ hn hc h => solve_spec hn hc h⟩

theorem Mixed.of_bounds (h : ∀ b ∈ blocks (ofSimpleGraph G,0), ∀ L : Chart G b,
    4 ≤ b.2.1.length → k < b.2.2.length → ¬ Covered k L.labelled →
    ∀ C : Gap.Cover L.labelled, Trim.Recorded (localCover (ofSimpleGraph G,b)) C →
      Bounds C (f (graphInput L.labelled,localCover (ofSimpleGraph G,b)))) :
    Mixed k f G := by
  intro b hb L hn
  by_cases he : b.2.2.length ≤ k
  · exact .inl he
  by_cases hs : Covered k L.labelled
  · exact .inr (.inl hs)
  exact .inr (.inr (h b hb L hn (lt_of_not_ge he) hs))

theorem Mixed.of_near (h : Slim.Near.Local k k G) : Mixed k f G := by
  intro b hb L hn
  rcases h b hb L hn with he|he
  · exact .inl he
  exact .inr (.inl (.inl he))

theorem Mixed.of_supported (h : Slim.Supported G k) : Mixed k f G :=
  Mixed.of_near (Slim.Near.local_of_supported k h)

theorem Mixed.of_subcubic [DecidableRel G.Adj] (hn : 4 ≤ n) (hc : G.Connected)
    (hd : G.maxDegree ≤ 3) : Mixed k f G := by
  apply Mixed.of_supported
  apply Slim.supported_of_subcubic hn hc
  intro v
  have he : Gap.Slots.neigh G v = G.neighborFinset v := by ext; simp
  rw [he,G.card_neighborFinset_eq_degree]
  exact (G.degree_le_maxDegree v).trans hd

theorem Mixed.of_remaining (hn : 4 ≤ n) (hc : G.Connected) (h : Remaining k f) :
    Mixed k f G := by
  apply Mixed.of_bounds
  intro b hb L hl _ he C hC
  have hr : 0 ∈ (ofSimpleGraph G).verts := List.mem_range.mpr (by omega : 0 < n)
  have hs := isSimpleConn_ofSimpleGraph (by omega) hc
  have hm := isBlocksAlg_blocks.2 _ _ hs.1.1 hs.2.1 hr
  exact h (L.two (hm.1 b hb).2.2.2.2.2 hl) hl he C _ hC

theorem bounded_reduction (hf : ComputableInPolyTime f encInstance encMasks)
    (h : Remaining k f) : Solves (solve k f) :=
  ⟨machine k hf,fun _ hn hc => solve_spec hn hc (.inr (Mixed.of_remaining hn hc h))⟩

end Poly.Residual
