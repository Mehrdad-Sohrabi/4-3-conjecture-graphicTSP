import Gap.Optimal

/-!
# Linearized perturbations on the optimal face

A perturbation preserving active inequalities is feasible in both directions
at a sufficiently small scale. Only rows of current degree two or three
can be tight. Degree two also marks the kink of the penalty.
-/

namespace Gap

open Finset Filter Topology
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {x z : V → V → ℝ}

/-- Fractional entries are those strictly between the bounds in (2). -/
def Frac (w : ℝ) : Prop := 0 < w ∧ w < 1

/-- The perturbation equations of the degree-penalty LP. -/
structure ActiveDirection (x z d : V → V → ℝ) : Prop where
  symm : ∀ i j, d i j = d j i
  fixed : ∀ i j, ¬ Frac (z i j) → d i j = 0
  rows : ∀ i, (deg z i = 2 ∨ deg z i = 3) → deg d i = 0
  triangle : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    deg x i < 3 → deg x j < 3 → deg x k < 3 →
    z i j + z j k + z k i = 2 → d i j + d j k + d k i = 0

private lemma keep_le {a b c : ℝ} (h : a ≤ b) (he : a = b → c = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, a + t * c ≤ b := by
  rcases h.eq_or_lt with heq | hlt
  · exact Eventually.of_forall fun t => by simp [he heq, heq]
  have ht : Tendsto (fun t : ℝ => a + t * c) (𝓝 0) (𝓝 a) := by
    simpa using (show Continuous (fun t : ℝ => a + t * c) by fun_prop).continuousAt
      (x := (0 : ℝ)) |>.tendsto
  exact (ht.eventually (eventually_lt_nhds hlt)).mono fun _ ht' => ht'.le

private lemma keep_ge {a b c : ℝ} (h : b ≤ a) (he : a = b → c = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, b ≤ a + t * c := by
  filter_upwards [keep_le (c := -c) (neg_le_neg h) (fun e => neg_eq_zero.mpr (he (neg_inj.mp e)))]
    with t ht
  linarith

private lemma keep_abs {a c : ℝ} (he : a = 2 → c = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, |a + t * c - 2| + |a + -t * c - 2| = 2 * |a - 2| := by
  rcases le_total a 2 with h | h
  · filter_upwards [keep_le h he, keep_le (c := -c) h (fun e => neg_eq_zero.mpr (he e))]
      with t ht ht'
    rw [abs_of_nonpos (by linarith : a + t * c - 2 ≤ 0),
      abs_of_nonpos (by linarith : a + -t * c - 2 ≤ 0), abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · filter_upwards [keep_ge h he, keep_ge (c := -c) h (fun e => neg_eq_zero.mpr (he e))]
      with t ht ht'
    rw [abs_of_nonneg (by linarith : 0 ≤ a + t * c - 2),
      abs_of_nonneg (by linarith : 0 ≤ a + -t * c - 2), abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private def move (z d : V → V → ℝ) (t : ℝ) (i j : V) := z i j + t * d i j

private lemma move_deg (z d : V → V → ℝ) (t : ℝ) (i : V) :
    deg (move z d t) i = deg z i + t * deg d i := by
  simp only [deg, move, sum_add_distrib, Finset.mul_sum]

private lemma move_feasible {d : V → V → ℝ} (hz : PenaltyFeasible x z)
    (hd : ActiveDirection x z d) :
    ∀ᶠ t : ℝ in 𝓝 0, PenaltyFeasible x (move z d t) := by
  have hbox : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, 0 ≤ move z d t i j ∧ move z d t i j ≤ 1 := by
    simp only [eventually_all]
    intro i j
    exact (keep_ge (hz.nonneg i j) (fun h => hd.fixed i j (by simp [Frac, h]))).and
      (keep_le (hz.capped i j) (fun h => hd.fixed i j (by simp [Frac, h])))
  have hh : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 3 ≤ deg x i → 3 ≤ deg (move z d t) i := by
    simp only [move_deg, eventually_all]
    intro i hi
    exact keep_ge (hz.high i hi) (fun h => hd.rows i (.inr h))
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      deg x i < 3 → deg x j < 3 → deg x k < 3 →
      move z d t i j + move z d t j k + move z d t k i ≤ 2 := by
    simp only [eventually_all]
    intro i j k hij hik hjk hi hj hk
    filter_upwards [keep_le (hz.tri i j k hij hik hjk hi hj hk)
      (hd.triangle i j k hij hik hjk hi hj hk)] with t h
    unfold move
    linarith
  filter_upwards [hbox, hh, ht] with t hbox' hh' ht'
  refine ⟨fun i j => (hbox' i j).1, ?_, fun i j => (hbox' i j).2, ?_, hh', ht'⟩
  · intro i j
    rw [move, move, hz.symm i j, hd.symm i j]
  · intro i j hij
    have h0 := hz.support i j hij
    simp [move, hd.fixed i j (by simp [Frac, h0]), h0]

/-- No nonzero perturbation can satisfy the active equations. -/
theorem PenaltyOptimal.rigid {d : V → V → ℝ} (hz : PenaltyOptimal x z)
    (hd : ActiveDirection x z d) : d = 0 := by
  have hf := move_feasible hz.toPenaltyFeasible hd
  have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => -t) by fun_prop).continuousAt (x := (0 : ℝ)) |>.tendsto
  have hp : ∀ᶠ t : ℝ in 𝓝 0, penalty (move z d t) + penalty (move z d (-t)) = 2 * penalty z := by
    have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, |deg (move z d t) i - 2| +
        |deg (move z d (-t)) i - 2| = 2 * |deg z i - 2| := by
      simp only [eventually_all, move_deg]
      intro i
      exact keep_abs (fun h => hd.rows i (.inl h))
    filter_upwards [hall] with t hall'
    simp only [penalty, ← sum_add_distrib, hall', Finset.mul_sum]
  obtain ⟨t, ⟨h1, h2, h3⟩, h4⟩ := (((hf.and ((ht.eventually hf).and hp)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).and eventually_mem_nhdsWithin).exists
  have he := hz.extreme _ _ h1 h2 (fun i j => by unfold move; ring) h3.le
  funext i j
  have he' := congrFun (congrFun he i) j
  change z i j + t * d i j = z i j + -t * d i j at he'
  exact (mul_eq_zero.mp (by linarith only [he'] : t * d i j = 0)).resolve_left
    (ne_of_gt (show 0 < t from h4))

end
end Gap
