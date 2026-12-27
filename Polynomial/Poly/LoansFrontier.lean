import Poly.LoansShortage

/-! # What a violation would force, after both transfer passes

A fixed search radius is used throughout. The residual configuration
is necessary for a violation and need not be sufficient. -/
namespace Poly.Transfers
open GraphicTSP GraphicTSP.Input Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Residual Poly.Layout.Physical
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)}

def ResidualBlock (k : ℕ) (G : SimpleGraph (Fin n)) :=
  Gap.TwoConnected G ∧ 4 ≤ n ∧ ¬ Covered k G ∧
    PackingMasks.test (graphInput G) = false ∧
    ∃ C : Gap.Cover G, let d := Trim.coverData (graphInput G)
      Trim.Recorded d C ∧ ¬ InBudget C d ∧ (∀ r : C.Piece, Unpaid d C r) ∧
        (∀ r : C.Piece, Loans.ShortAt d C r)

def ResidualInput (k : ℕ) (G : SimpleGraph (Fin n)) :=
  2 * Gap.LP G + 1 < 3 * (n:ℝ) ∧
    ∃ b ∈ blocks (ofSimpleGraph G,0), ∃ L : Chart G b,
      k < b.2.2.length ∧ ResidualBlock k L.labelled

theorem forced (hn : 4 ≤ n) (hc : G.Connected)
    (hf : ⌊4 * (Gap.LP G - 1) / 3⌋ < ((run k (graphInput G)).length : ℤ)) :
    ResidualInput k G := by
  have ht : ¬ WorksOn k G := fun h => (not_lt_of_ge (((algorithm k).2 G hn hc).2.2 h)) hf
  unfold WorksOn PricedBlock at ht
  push Not at ht
  obtain ⟨h0,b,hb,L,hl,he,hu,hm,C,hd,hc'⟩ := ht
  have hr : 0 ∈ (ofSimpleGraph G).verts := List.mem_range.mpr (by omega : 0 < n)
  have hs := isSimpleConn_ofSimpleGraph (by omega) hc
  have hg := L.two ((isBlocksAlg_blocks.2 _ _ hs.1.1 hs.2.1 hr).1 b hb).2.2.2.2.2 hl
  refine ⟨h0,b,hb,L,he,hg,hl,hu,?_,C,hd,hc',?_,?_⟩
  · simpa using hm
  · exact unpaid hd hg (fun hh => hc' (.inl (.inl (.inr hh))))
  exact Loans.short_at hd hg (fun hh => hc' (.inr (.inl hh)))

theorem all_graphs (k : ℕ) :
    RunsInPolyTime encGraphInput encVertexList (run k) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
      IsTourOutput G (run k (graphInput G)) ∧
      (run k (graphInput G)).length ≤ 2*(n-1) ∧
      (((run k (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ ∨ ResidualInput k G) := by
  refine ⟨(algorithm k).1,?_⟩
  intro n G hn hc
  obtain ⟨ho,hb,_⟩ := (algorithm k).2 G hn hc
  exact ⟨ho,hb,or_iff_not_imp_left.mpr (fun he => forced hn hc (lt_of_not_ge he))⟩

theorem exclusion_suffices
    (h : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), ¬ ResidualBlock k G) : Solves (run k) := by
  refine ⟨(algorithm k).1,?_⟩
  intro n G hn hc
  obtain ⟨ho,_,ha⟩ := (all_graphs k).2 G hn hc
  refine ⟨ho,ha.resolve_right ?_⟩
  rintro ⟨_,_,_,L,_,hh⟩
  exact h L.labelled hh

end Poly.Transfers
