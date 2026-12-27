import Poly.InsideJoint

namespace Poly.Transfers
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
      RingObstruction C ∧ (∀ r : C.Piece, Collision d C r)

theorem narrow (h : ResidualBlock k G) : Obstructed k G := by
  obtain ⟨hg,hn,hu,hp,C,hd,hf,ha,hs⟩ := h
  refine ⟨hg,hn,hu,hp,C,hd,?_,obstruction_of_forced hn (fun r => forced_root (ha r)),
    fun r => collision hf (ha r) (hs r)⟩
  exact lt_of_not_ge fun h' => Bool.false_ne_true
    (hp.symm.trans ((PackingMasks.accepts_iff (hg.connected (by simp;omega)) (by omega) hd).mpr h'))

def Exception (k : ℕ) (G : SimpleGraph (Fin n)) :=
  2 * Gap.LP G + 1 < 3 * (n:ℝ) ∧
    ∃ b ∈ blocks (ofSimpleGraph G,0), ∃ L : Chart G b,
      k < b.2.2.length ∧ Obstructed k L.labelled

theorem necessary (hn : 4 ≤ n) (hc : G.Connected)
    (hf : ⌊4 * (Gap.LP G - 1) / 3⌋ < ((run k (graphInput G)).length : ℤ)) :
    Exception k G := by
  obtain ⟨h,b,hb,L,hl,hr⟩ := forced hn hc hf
  exact ⟨h,b,hb,L,hl,narrow hr⟩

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
  exclusion_suffices fun G h' => h G (narrow h')

theorem family (hn : 4 ≤ n) (hc : G.Connected)
    (h : ∀ b ∈ blocks (ofSimpleGraph G,0), ∀ L : Chart G b, k < b.2.2.length →
      4 ≤ b.2.1.length → ¬ Covered k L.labelled →
      PackingMasks.test (graphInput L.labelled) = false →
      ∀ C : Gap.Cover L.labelled, let d := Trim.coverData (graphInput L.labelled)
        Trim.Recorded d C → ¬ RingObstruction C ∨ ∃ r : C.Piece, ClearRoot d C r) :
    IsTourOutput G (run k (graphInput G)) ∧
    ((run k (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  obtain ⟨ho,_,ht⟩ := (certified k).2 G hn hc
  refine ⟨ho,ht.resolve_right ?_⟩
  rintro ⟨_,b,hb,L,he,_,hl,hu,hp,C,hd,_,hr,ha⟩
  obtain ⟨r,hh⟩ := (h b hb L he hl hu hp C hd).resolve_left (not_not.mpr hr)
  obtain ⟨X,hw,hm,_,_,_,_,⟨j,hj,ht',hg⟩,_⟩ := ha r
  exact hh X hw hm j hj ht' hg

end Poly.Transfers
