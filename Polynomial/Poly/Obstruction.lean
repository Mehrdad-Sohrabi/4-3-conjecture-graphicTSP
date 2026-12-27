import Poly.PriceCriterion

/-! # A necessary structure in every failure of the sharp cost bound

The quantified obstruction holds for every root of the same recorded
block. The time bound, the walk property and the weaker length bound do
not require any exclusion assumption. -/
namespace Poly.Combined
open GraphicTSP GraphicTSP.Input Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Residual Poly.Layout.Physical
open scoped Classical

variable {n k : ℕ} {G : SimpleGraph (Fin n)}

def BadBlock (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  Gap.TwoConnected G ∧ 4 ≤ n ∧ ¬ Covered k G ∧
    PackingMasks.test (graphInput G) = false ∧
    ∃ C : Gap.Cover G, let d := Trim.coverData (graphInput G)
      Trim.Recorded d C ∧ ¬ InBudget C d ∧ (∀ r : C.Piece, Obstruction d C r)

def BadInput (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  2 * Gap.LP G + 1 < 3 * (n:ℝ) ∧
    ∃ b ∈ blocks (ofSimpleGraph G,0), ∃ L : Chart G b, k < b.2.2.length ∧ BadBlock k L.labelled

theorem failure (hn : 4 ≤ n) (hc : G.Connected)
    (hf : ⌊4 * (Gap.LP G - 1) / 3⌋ < ((run k (graphInput G)).length : ℤ)) :
    BadInput k G := by
  have ht : ¬ WorksOn k G := fun h => (not_lt_of_ge (((algorithm k).2 G hn hc).2.2 h)) hf
  unfold WorksOn PricedBlock at ht
  push Not at ht
  obtain ⟨h0,b,hb,L,hl,he,hu,hm,C,hd,hc'⟩ := ht
  have hr : 0 ∈ (ofSimpleGraph G).verts := List.mem_range.mpr (by omega : 0 < n)
  have hs := isSimpleConn_ofSimpleGraph (by omega) hc
  have hg := L.two ((isBlocksAlg_blocks.2 _ _ hs.1.1 hs.2.1 hr).1 b hb).2.2.2.2.2 hl
  refine ⟨h0,b,hb,L,he,hg,hl,hu,?_,C,hd,hc',?_⟩
  · simpa using hm
  exact every_root hd hg (fun hh => hc' (.inl (.inr hh)))

theorem guaranteed (hn : 4 ≤ n) (hc : G.Connected) (h : ¬ BadInput k G) :
    IsTourOutput G (run k (graphInput G)) ∧
      ((run k (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ :=
  ⟨((algorithm k).2 G hn hc).1,le_of_not_gt fun hf => h (failure hn hc hf)⟩

theorem subcubic (k : ℕ) [DecidableRel G.Adj] (hn : 4 ≤ n) (hc : G.Connected)
    (hd : G.maxDegree ≤ 3) :
    IsTourOutput G (run k (graphInput G)) ∧
      ((run k (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ :=
  solve_spec hn hc (.inr (Mixed.of_subcubic hn hc hd))

end Poly.Combined
