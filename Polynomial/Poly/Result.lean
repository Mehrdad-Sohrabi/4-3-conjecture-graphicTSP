import Poly.ResidualBlocks
import Poly.ResidualRings
import Poly.PackingMasksSolve

/-! # A single binary-input machine and the residual task

Each block may use its own proof. The algorithm need not decide which
proof applies. The test refers to the actual labelled block and the
cover computed from it. A rejected block may still have a good tour.
-/
namespace Poly.Result
open GraphicTSP GraphicTSP.Input Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Residual

variable {n k : ℕ} {G : SimpleGraph (Fin n)}

def WorksOn (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  3*(n:ℝ) ≤ 2*Gap.LP G + 1 ∨
    ∀ b ∈ blocks (ofSimpleGraph G,0), ∀ L : Chart G b, 4 ≤ b.2.1.length →
      b.2.2.length ≤ k ∨ Covered k L.labelled ∨ PackingMasks.test (graphInput L.labelled) = true

def run (k : ℕ) := solve k PackingMasks.generator

theorem mixed (h : WorksOn k G) (hn : 4 ≤ n) (hc : G.Connected) :
    3*(n:ℝ) ≤ 2*Gap.LP G + 1 ∨ Mixed k PackingMasks.generator G := by
  rcases h with h|h
  · exact .inl h
  right
  refine Mixed.of_bounds ?_
  intro b hm L hl he hu C hd
  have ht := ((h b hm L hl).resolve_left (not_le.mpr he)).resolve_left hu
  have hr : 0 ∈ (ofSimpleGraph G).verts := List.mem_range.mpr (by omega : 0 < n)
  have hs := isSimpleConn_ofSimpleGraph (by omega) hc
  have hb := isBlocksAlg_blocks.2 _ _ hs.1.1 hs.2.1 hr
  have hg := L.two (hb.1 b hm).2.2.2.2.2 hl
  refine PackingMasks.bounds hg hl hd ?_
  apply (PackingMasks.accepts_iff (hg.connected (by simp;omega)) (by omega) hd).mp
  rw [localCover,L.relabel_eq]
  exact ht

/-- The machine returns a valid spanning closed walk on every connected
input of order at least four. Only the sharper length bound is restricted. -/
theorem algorithm (k : ℕ) :
    RunsInPolyTime encGraphInput encVertexList (run k) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
      IsTourOutput G (run k (graphInput G)) ∧
      (run k (graphInput G)).length ≤ 2*(n-1) ∧
      (WorksOn k G → ((run k (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋) := by
  refine ⟨Residual.machine k PackingMasks.generator_time,?_⟩
  intro n G hn hc
  exact ⟨(finish_spec (by omega) hc _).1,(finish_spec (by omega) hc _).2.1,
    fun h => (solve_spec hn hc (mixed h hn hc)).2⟩

theorem subcubic (k : ℕ) [DecidableRel G.Adj] (hn : 4 ≤ n) (hc : G.Connected)
    (hd : G.maxDegree ≤ 3) :
    IsTourOutput G (run k (graphInput G)) ∧
    ((run k (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ :=
  solve_spec hn hc (.inr (Mixed.of_subcubic hn hc hd))

/-- A remaining generator may use the canonical cover, computed internally.
It must work only if the earlier sufficient tests fail. -/
def Missing (k : ℕ) (f : Generator) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, Gap.TwoConnected G → 4 ≤ n →
    ¬ Covered k G → PackingMasks.test (graphInput G) = false →
    let d := Trim.coverData (graphInput G)
    ∀ C : Gap.Cover G, Trim.Recorded d C → Bounds C (f (graphInput G,d))

theorem complete {f : Generator} (hf : ComputableInPolyTime f encInstance encMasks)
    (h : Missing k f) : Solves (solve k (addRings f)) := by
  refine ⟨Residual.machine k (addRings_time hf),?_⟩
  intro n G hn hc
  apply solve_spec hn hc
  right
  refine Mixed.of_bounds ?_
  intro b hm L hl _ hu C hd
  have hr : 0 ∈ (ofSimpleGraph G).verts := List.mem_range.mpr (by omega : 0 < n)
  have hs := isSimpleConn_ofSimpleGraph (by omega) hc
  have hb := isBlocksAlg_blocks.2 _ _ hs.1.1 hs.2.1 hr
  have hg := L.two (hb.1 b hm).2.2.2.2.2 hl
  rw [localCover,L.relabel_eq] at hd ⊢
  cases ht : PackingMasks.test (graphInput L.labelled) with
  | true =>
    have hp := (PackingMasks.accepts_iff (hg.connected (by simp;omega)) (by omega) hd).mp ht
    exact Outer.Direct.more (PackingMasks.bounds hg hl hd hp) fun _ hy => List.mem_append.mpr (.inl hy)
  | false =>
    exact Outer.Direct.more (h hg hl hu ht C hd) fun _ hy => List.mem_append.mpr (.inr hy)

end Poly.Result
