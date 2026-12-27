import Poly.FamilyBridge

/-! # Polynomial time on mixtures of capped and cubic blocks

The cap bounds only the noncubic blocks. The algorithm accepts arbitrary
graphs. Its proof uses the structural condition on the computed blocks,
or the high LP condition, without testing either one.
-/
namespace Poly.Block.Family
open GraphicTSP Turing.MultiTapeTM ComputableInPolyTime

def routine (k : ℕ) : Routine := fun p =>
  if p.2.2.2.length ≤ max 9 k then exactBlock (max 9 k) p else liftBest p

theorem routine_time (k : ℕ) :
    ComputableInPolyTime (routine k) encCall (encList encUnary) := by
  have hl : ComputableInPolyTime (fun p : Call => p.2.2.2.length) encCall encUnary := by
    unfold encCall encEntry
    polytime
  exact ComputableInPolyTime.ite_decide
    (unary_le' hl (const _)) (exact_time _) lift_time

def Mixed {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :=
  ∀ b ∈ blocks (ofSimpleGraph G,0), 4 ≤ b.2.1.length →
    b.2.2.length ≤ k ∨ ((ofSimpleGraph G).induce b.2.1).IsCubic

theorem mixed_blocks (k : ℕ) :
    RunsInPolyTime encGraphInput encVertexList (tour (routine k)) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
      Mixed G k ∨ 3*(n:ℝ) ≤ 2*Gap.LP G + 1 →
      IsTourOutput G (tour (routine k) (graphInput G)) ∧
      ((tour (routine k) (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  refine ⟨tour_machine (routine_time k),?_⟩
  intro n G hn hc h
  rcases h with h|h
  · apply batch_bound _ hn hc
    intro b hm w hw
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
      exact he ((small L hlt).trans (le_max_left _ _))
    have h3 := (h b hm hl).resolve_left fun hk => he (hk.trans (le_max_right _ _))
    exact good L hw hs.1 hl h3 (bridge L (hb.1 b hm).2.2.2.2.2 (by omega))
  exact ⟨(finish_spec (by omega) hc _).1, high_lp hn hc h _⟩

end Poly.Block.Family
