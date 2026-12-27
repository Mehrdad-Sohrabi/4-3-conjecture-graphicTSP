import Poly.Prices
import GraphicTSP.Found.Join.MinJoin
import GraphicTSP.Found.Join.TwoThirds

/-! # The optional shortcut on page 6
Use a signed min-join with empty target.  The degree-penalty argument
below adapts the proof of TwoThirds.exists_evenOn_le by BSS.
-/
namespace Poly.Affine
open GraphicTSP GraphicTSP.TwoThirds Finset Turing.MultiTapeTM ComputableInPolyTime
variable {G : MGraph}

theorem recover (hG : G.WF) (w : G.Edge → ℚ) {D : List ℕ}
    (hD : ∀ v ∈ D, G.deg v = 3) (C : G.Edge → Bool) (hC : G.IsEvenSet C)
    (hle : 3 * G.wsum (shifted G D w) C ≤ 2 * G.wsum (shifted G D w) (fun _ => true)) :
    G.EvenOn D C ∧ 3 * G.wsum w C ≤ 2 * G.wsum w (fun _ => true) := by
  set S := D.toFinset with hS
  set A : ℚ := ∑ e, |w e| with hA
  set M : ℚ := A + 1 with hM
  set n : G.Edge → ℚ := fun e ↦ (if (G.ends e).1 ∈ S then 1 else 0) +
      (if (G.ends e).2 ∈ S then 1 else 0) with hn
  change 3 * G.wsum (fun e => w e - M * n e) C ≤
    2 * G.wsum (fun e => w e - M * n e) (fun _ => true) at hle
  refine ⟨⟨hC, ?_⟩, ?_⟩
  all_goals
    -- the degrees on `D` are `0` or `2`
    have hdeg : ∀ v ∈ S, G.degOf (G.ind C) v = 0 ∨ G.degOf (G.ind C) v = 2 := by
      intro v hv
      have h3 := hD v (List.mem_toFinset.1 hv)
      have hvG : v ∈ G.verts := by
        by_contra hvG
        have := MGraph.degOf_eq_zero_of_not_mem hG 1 hvG
        rw [← MGraph.deg_eq_degOf_one] at this
        omega
      have hle3 := MGraph.degOf_ind_le C v
      obtain ⟨k, hk⟩ := hC v hvG
      omega
    -- the sums of degrees over `D`
    have hX : ∑ e, (if C e then n e else 0) = ((∑ v ∈ S, G.degOf (G.ind C) v : ℕ) : ℚ) := by
      rw [sum_degOf_eq hG]
      push_cast
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hCe : C e <;> simp [hCe, MGraph.ind, hn]
    have hY : ∑ e, n e = 3 * (S.card : ℚ) := by
      have h1 : ∑ v ∈ S, G.deg v = 3 * S.card := by
        rw [Finset.sum_congr rfl fun v hv ↦ hD v (List.mem_toFinset.1 hv)]
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : ((∑ v ∈ S, G.deg v : ℕ) : ℚ) = ∑ e, n e := by
        simp_rw [MGraph.deg_eq_degOf_one]
        rw [sum_degOf_eq hG]
        push_cast
        simp [hn]
      rw [← h2, h1]
      push_cast
      ring
    have hwC : G.wsum (fun e ↦ w e - M * n e) C =
        G.wsum w C - M * ∑ e, (if C e then n e else 0) := by
      unfold MGraph.wsum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    have hwE : G.wsum (fun e ↦ w e - M * n e) (fun _ ↦ true) =
        G.wsum w (fun _ ↦ true) - M * ∑ e, n e := by
      simp [MGraph.wsum, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hwC, hwE, hX, hY] at hle
    have hAC := abs_wsum_le w C
    have hAE := abs_wsum_le w (fun _ ↦ true)
    rw [← hA, abs_le] at hAC hAE
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun e _ ↦ abs_nonneg _
    have hM0 : 0 ≤ M := by linarith
    -- every degree on `D` is two
    have hall : ∀ v ∈ D, G.degOf (G.ind C) v = 2 := by
      intro v hvD
      by_contra hne
      have hv : v ∈ S := List.mem_toFinset.2 hvD
      have h0 : G.degOf (G.ind C) v = 0 := (hdeg v hv).resolve_right hne
      have hX' : ∑ u ∈ S, G.degOf (G.ind C) u + 2 ≤ 2 * S.card := by
        rw [← Finset.add_sum_erase _ _ hv, h0]
        have hle2 : ∑ u ∈ S.erase v, G.degOf (G.ind C) u ≤ ∑ u ∈ S.erase v, 2 :=
          Finset.sum_le_sum fun u hu ↦ by
            rcases hdeg u (Finset.mem_of_mem_erase hu) with h | h <;> omega
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hv] at hle2
        have : 1 ≤ S.card := Finset.card_pos.2 ⟨v, hv⟩
        rw [mul_comm] at hle2
        omega
      have hXQ : ((∑ u ∈ S, G.degOf (G.ind C) u : ℕ) : ℚ) + 2 ≤ 2 * S.card := by
        exact_mod_cast hX'
      have := mul_le_mul_of_nonneg_left hXQ hM0
      nlinarith
  · exact hall
  · have hsum : ∑ u ∈ S, G.degOf (G.ind C) u = 2 * S.card := by
      rw [Finset.sum_congr rfl fun u hu ↦ hall u (List.mem_toFinset.1 hu)]
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum] at hle
    push_cast at hle
    linarith

def chooseEven (x : PriceInput) : List Bool :=
  (minJoin Matching.edmondsAlg (query x)).getD []

theorem chooseEven_time :
    ComputableInPolyTime chooseEven encPrice encBoolList :=
  optionGetDWithInput (isMinJoinAlg_minJoin_edmondsAlg.1.comp query_time) (const [])

theorem chooseEven_machine : RunsInPolyTime encPrice encBoolList chooseEven :=
  runsInPolyTime_of_computableInPolyTime chooseEven_time

theorem chooseEven_spec (hG : G.WF) (hb : G.NoBridge) (w : G.Edge → ℚ) {D : List ℕ}
    (hD : ∀ v ∈ D, G.deg v = 3) :
    let C := G.bits (chooseEven (G,D,List.ofFn w))
    G.EvenOn D C ∧ 3 * G.wsum w C ≤ 2 * G.wsum w (fun _ => true) := by
  obtain ⟨J,hJ,hcost⟩ := exists_even_le hG hb (shifted G D w)
  have hf := (feasible_iff D w J).mpr hJ
  have h := isMinJoinAlg_minJoin_edmondsAlg.2 (query (G,D,List.ofFn w)) hG
    (prices_length D w)
  unfold chooseEven
  cases he : minJoin Matching.edmondsAlg (query (G,D,List.ofFn w)) with
  | none =>
    rw [he] at h
    exact (h J hf).elim
  | some l =>
    rw [he] at h
    obtain ⟨hL,hop⟩ := h
    apply recover hG w hD (G.bits l) ((feasible_iff D w _).mp hL)
    have hle := hop J hf
    change (query (G,D,List.ofFn w)).cost (G.bits l) ≤ (query (G,D,List.ofFn w)).cost J at hle
    rw [cost_eq D w (G.bits l), cost_eq D w J] at hle
    exact le_trans (mul_le_mul_of_nonneg_left hle (by norm_num)) hcost

end Poly.Affine
