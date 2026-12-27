import Poly.EarPayRoots

namespace Poly.ArmSolver
open GraphicTSP GraphicTSP.Input Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Residual Poly.Layout.Physical
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)}

/-- Necessary configuration on one block in case of excess cost. -/
def Obstructed (k : ℕ) (G : SimpleGraph (Fin n)) :=
  Gap.TwoConnected G ∧ 4 ≤ n ∧ ¬ Covered k G ∧
    PackingMasks.test (graphInput G) = false ∧
    ∃ C : Gap.Cover G, let d := Trim.coverData (graphInput G)
      Trim.Recorded d C ∧
      n + 2 + 2 * C.defect < 6 * PackingMasks.cycles G d + 3 * PackingMasks.isolated G d ∧
      RingObstruction C ∧ (∀ r : C.Piece, Collision d C r ∧ ArmPay.FailsAt d C r)

def Exception (k : ℕ) (G : SimpleGraph (Fin n)) :=
  2 * Gap.LP G + 1 < 3 * (n:ℝ) ∧
    ∃ b ∈ blocks (ofSimpleGraph G,0), ∃ L : Chart G b,
      k < b.2.2.length ∧ Obstructed k L.labelled

theorem necessary (hn : 4 ≤ n) (hc : G.Connected)
    (hf : ⌊4 * (Gap.LP G - 1) / 3⌋ < ((run k (graphInput G)).length : ℤ)) :
    Exception k G := by
  have ht : ¬ WorksOn k G := fun h => (not_lt_of_ge (((algorithm k).2 G hn hc).2.2 h)) hf
  unfold WorksOn PricedBlock at ht
  push Not at ht
  obtain ⟨h0,b,hb,L,hl,he,hu,hm,C,hd,hc'⟩ := ht
  have hr : 0 ∈ (ofSimpleGraph G).verts := List.mem_range.mpr (by omega : 0 < n)
  have hs := isSimpleConn_ofSimpleGraph (by omega) hc
  have hg := L.two ((isBlocksAlg_blocks.2 _ _ hs.1.1 hs.2.1 hr).1 b hb).2.2.2.2.2 hl
  have hs : PackingMasks.test (graphInput L.labelled) = false := by simpa using hm
  have hf' : ¬ Transfers.InBudget C (Trim.coverData (graphInput L.labelled)) :=
    fun h => hc' (.inl h)
  have ho := unpaid hd hg (fun h => hf' (.inl (.inl (.inr h))))
  have ht := Loans.short_at hd hg (fun h => hf' (.inr (.inl h)))
  refine ⟨h0,b,hb,L,he,hg,hl,hu,hs,C,hd,?_,
    obstruction_of_forced hl (fun r => forced_root (ho r)),fun r =>
      ⟨collision hf' (ho r) (ht r),ArmPay.failure (fun h => hc' (.inr h)) r⟩⟩
  exact lt_of_not_ge fun h' => Bool.false_ne_true
    (hs.symm.trans ((PackingMasks.accepts_iff (hg.connected (by simp;omega)) (by omega) hd).mpr h'))

theorem certified (k : ℕ) :
    RunsInPolyTime encGraphInput encVertexList (run k) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
      IsTourOutput G (run k (graphInput G)) ∧
      (run k (graphInput G)).length ≤ 2*(n-1) ∧
      (((run k (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ ∨ Exception k G) := by
  refine ⟨(algorithm k).1,?_⟩
  intro n G hn hc
  obtain ⟨ho,hb,_⟩ := (algorithm k).2 G hn hc
  exact ⟨ho,hb,or_iff_not_imp_left.mpr (fun he => necessary hn hc (lt_of_not_ge he))⟩

theorem from_exclusion
    (h : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), ¬ Obstructed k G) : Solves (run k) :=
  by
    refine ⟨(algorithm k).1,?_⟩
    intro n G hn hc
    obtain ⟨ho,_,ha⟩ := (certified k).2 G hn hc
    refine ⟨ho,ha.resolve_right ?_⟩
    rintro ⟨_,_,_,L,_,hh⟩
    exact h L.labelled hh

theorem family (hn : 4 ≤ n) (hc : G.Connected)
    (h : ∀ b ∈ blocks (ofSimpleGraph G,0), ∀ L : Chart G b, k < b.2.2.length →
      4 ≤ b.2.1.length → ¬ Covered k L.labelled →
      PackingMasks.test (graphInput L.labelled) = false →
      ∀ C : Gap.Cover L.labelled, let d := Trim.coverData (graphInput L.labelled)
        Trim.Recorded d C → ¬ RingObstruction C ∨ (∃ r : C.Piece, ClearRoot d C r) ∨
          (∃ r : C.Piece, ArmPay.SafeRoot d C r)) :
    IsTourOutput G (run k (graphInput G)) ∧
    ((run k (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  obtain ⟨ho,_,ht⟩ := (certified k).2 G hn hc
  refine ⟨ho,ht.resolve_right ?_⟩
  rintro ⟨_,b,hb,L,he,_,hl,hu,hp,C,hd,_,hr,ha⟩
  rcases (h b hb L he hl hu hp C hd).resolve_left (not_not.mpr hr) with ⟨r,hh⟩|⟨r,hh⟩
  · obtain ⟨X,hw,hm,_,_,_,_,⟨j,hj,ht',hg⟩,_⟩ := (ha r).1
    exact hh X hw hm j hj ht' hg
  obtain ⟨X,hw,hm,_,j,hj,_,hg⟩ := (ha r).2
  exact hh X hw hm j hj (ArmPay.difficult hg hm)

end Poly.ArmSolver
