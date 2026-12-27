import Poly.Expanded
import Poly.SortedTrials
import Poly.SortedHybrid

/-! # Polynomial walk controller with terminal calculations on the computed layout

The branch is run unconditionally. Its price test is only a sufficient
condition in the proof. Every connected graph receives a polynomial-time
walk, and the sharper result applies when each block admits one of the
verified prices. -/
namespace Poly.BlockAlgorithm
open GraphicTSP GraphicTSP.Input Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Residual Poly.Layout.Physical

variable {n k : ℕ} {G : SimpleGraph (Fin n)}

def extra : Generator := fun p => Expanded.extra p ++ Layout.Physical.trials p
def allMasks := addRings extra
def run (k : ℕ) := solve k allMasks

theorem extra_time : ComputableInPolyTime extra encInstance encMasks :=
  listAppend' Expanded.extra_time Layout.Physical.trials_time

def InBudget (C : Gap.Cover G) (d : Trim.Record) := Expanded.InBudget C d ∨ Funded C d

theorem good (hg : Gap.TwoConnected G) (hl : 3 ≤ Fintype.card (Fin n))
    {d : Trim.Record} {C : Gap.Cover G} (hd : Trim.Recorded d C) (h : InBudget C d) :
    Bounds C (extra (graphInput G,d)) := by
  rcases h with h|h
  · exact Outer.Direct.more (Expanded.good hg hl hd h) fun _ hy => List.mem_append.mpr (.inl hy)
  obtain ⟨r,v,hv,hb⟩ := hybrid hd hg hl h
  exact Outer.Direct.more (tried hd v hv rfl hb) fun _ hy => List.mem_append.mpr (.inr hy)

theorem regular_block (hg : Gap.TwoConnected G) (hl : 3 ≤ Fintype.card (Fin n))
    {d : Trim.Record} {C : Gap.Cover G} (hd : Trim.Recorded d C) (h : ∃ r, Regular C r) :
    Bounds C (extra (graphInput G,d)) :=
  good hg hl hd (.inr (Funded.of_resolved (regular hd hg hl h)))

def PricedBlock (G : SimpleGraph (Fin n)) : Prop :=
  ∀ C : Gap.Cover G, Trim.Recorded (Trim.coverData (graphInput G)) C →
    InBudget C (Trim.coverData (graphInput G))

def WorksOn (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  3*(n:ℝ) ≤ 2*Gap.LP G + 1 ∨
    ∀ b ∈ blocks (ofSimpleGraph G,0), ∀ L : Chart G b, 4 ≤ b.2.1.length →
      b.2.2.length ≤ k ∨ Covered k L.labelled ∨
        PackingMasks.test (graphInput L.labelled) = true ∨ PricedBlock L.labelled

theorem extends_controller (h : Result.WorksOn k G) : WorksOn k G := by
  rcases h with h|h
  · exact .inl h
  exact .inr fun b hb L hl => (h b hb L hl).imp_right fun hh => hh.imp_right Or.inl

theorem mixed (h : WorksOn k G) (hn : 4 ≤ n) (hc : G.Connected) :
    3*(n:ℝ) ≤ 2*Gap.LP G + 1 ∨ Mixed k allMasks G := by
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
  rw [localCover,L.relabel_eq] at hd ⊢
  rcases ht with ht|ht
  · have hh := (PackingMasks.accepts_iff (hg.connected (by simp;omega)) (by omega) hd).mp ht
    exact Outer.Direct.more (PackingMasks.bounds hg hl hd hh)
      fun _ hy => List.mem_append.mpr (.inl hy)
  exact Outer.Direct.more (good hg (by simp;omega) hd (ht C hd))
    fun _ hy => List.mem_append.mpr (.inr hy)

theorem algorithm (k : ℕ) :
    RunsInPolyTime encGraphInput encVertexList (run k) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
      IsTourOutput G (run k (graphInput G)) ∧
      (run k (graphInput G)).length ≤ 2*(n-1) ∧
      (WorksOn k G → ((run k (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋) := by
  refine ⟨Residual.machine k (addRings_time extra_time),?_⟩
  intro n G hn hc
  exact ⟨(finish_spec (by omega) hc _).1,(finish_spec (by omega) hc _).2.1,
    fun h => (solve_spec hn hc (mixed h hn hc)).2⟩

def Missing (k : ℕ) (f : Generator) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, Gap.TwoConnected G → 4 ≤ n →
    ¬ Covered k G → PackingMasks.test (graphInput G) = false →
    let d := Trim.coverData (graphInput G)
    ∀ C : Gap.Cover G, Trim.Recorded d C → ¬ InBudget C d → Bounds C (f (graphInput G,d))

theorem complete {f : Generator} (hf : ComputableInPolyTime f encInstance encMasks)
    (h : Missing k f) :
    Solves (solve k (addRings (fun p => extra p ++ f p))) := by
  refine Result.complete (listAppend' extra_time hf) ?_
  intro n G hg hn hu ht d C hd
  by_cases hh : InBudget C d
  · exact Outer.Direct.more (good hg (by simp;omega) hd hh) fun _ hy => List.mem_append.mpr (.inl hy)
  exact Outer.Direct.more (h hg hn hu ht C hd hh) fun _ hy => List.mem_append.mpr (.inr hy)

/-- A statement solely about costs on the graphs that reach the final branch. -/
def Remaining (k : ℕ) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, Gap.TwoConnected G → 4 ≤ n →
    ¬ Covered k G → PackingMasks.test (graphInput G) = false →
    let d := Trim.coverData (graphInput G)
    ∀ C : Gap.Cover G, Trim.Recorded d C → ¬ Expanded.InBudget C d →
      ¬ Resolved C d → Funded C d

theorem from_local_prices (h : Remaining k) : Solves (run k) := by
  apply Result.complete extra_time
  intro n G hg hn hu ht d C hd
  apply good hg (by simp;omega) hd
  by_cases he : Expanded.InBudget C d
  · exact .inl he
  right
  by_cases hh : Resolved C d
  · exact Funded.of_resolved hh
  exact h hg hn hu ht C hd he hh

end Poly.BlockAlgorithm
