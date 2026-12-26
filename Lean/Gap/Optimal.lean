import Gap.Penalty

/-!
# The optimal face in Theorem 3.1

Minimize penalty and then total weight. Restrict to a minimal positive
support. Maximizing the sum of coordinate squares there produces a point
that admits no nontrivial midpoint decomposition with affine penalty.
The latter includes every perturbation staying on the chosen sides of
degree two.
-/

namespace Gap

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {x z : V → V → ℝ}

/-- The optimality and extremality properties used in Section 3. -/
structure PenaltyOptimal (x z : V → V → ℝ) : Prop extends PenaltyFeasible x z where
  optimal : ∀ w, PenaltyFeasible x w → penalty z ≤ penalty w
  secondary : ∀ w, PenaltyFeasible x w → penalty w ≤ penalty z → cost z ≤ cost w
  minimal : ∀ w, PenaltyFeasible x w → penalty w ≤ penalty z → cost w ≤ cost z →
    (∀ i j, z i j = 0 → w i j = 0) → ∀ i j, w i j = 0 → z i j = 0
  extreme : ∀ u v, PenaltyFeasible x u → PenaltyFeasible x v →
    (∀ i j, u i j + v i j = 2 * z i j) → penalty u + penalty v ≤ 2 * penalty z → u = v

private lemma cont_deg (i : V) : Continuous fun w : V → V → ℝ => deg w i :=
  continuous_finsetSum _ fun j _ => continuous_apply_apply i j

private lemma cont_penalty : Continuous (penalty (V := V)) :=
  continuous_finsetSum _ fun i _ => ((cont_deg i).sub continuous_const).abs

private lemma cont_cost : Continuous (cost (V := V)) :=
  (continuous_finsetSum _ fun i _ => cont_deg i).div_const _

theorem penalty_compact (x : V → V → ℝ) : IsCompact {w | PenaltyFeasible x w} := by
  refine (isCompact_Icc (a := (0 : V → V → ℝ)) (b := 1)).of_isClosed_subset ?_
    (fun _ hw => ⟨hw.nonneg, hw.capped⟩)
  apply isClosed_of_closure_subset
  intro z hz
  have ev (i j : V) : Continuous (fun w : V → V → ℝ => w i j) := continuous_apply_apply i j
  have cl {s : Set (V → V → ℝ)} (hs : IsClosed s) (h : ∀ w, PenaltyFeasible x w → w ∈ s) :
      z ∈ s := closure_minimal (fun w hw => h w hw) hs hz
  constructor
  · intro i j
    exact cl (isClosed_le (continuous_const (y := 0)) (ev i j)) fun _ h => h.nonneg i j
  · intro i j
    exact cl (isClosed_eq (ev i j) (ev j i)) fun _ h => h.symm i j
  · intro i j
    exact cl (isClosed_le (ev i j) (continuous_const (y := 1))) fun _ h => h.capped i j
  · intro i j hij
    exact cl (isClosed_eq (ev i j) (continuous_const (y := 0))) fun _ h => h.support i j hij
  · intro i hi
    exact cl (isClosed_le (continuous_const (y := 3)) (cont_deg i)) fun _ h => h.high i hi
  · intro i j k ij ik jk hi hj hk
    exact cl (isClosed_le (((ev i j).add (ev j k)).add (ev k i)) (continuous_const (y := 2)))
      fun _ h => h.tri i j k ij ik jk hi hj hk

private def energy (z : V → V → ℝ) : ℝ := ∑ i, ∑ j, (z i j)^2

private lemma energy_strict {u v : V → V → ℝ}
    (hm : ∀ i j, u i j + v i j = 2 * z i j) (hne : u ≠ v) :
    2 * energy z < energy u + energy v := by
  obtain ⟨a, b, hab⟩ : ∃ a b, u a b ≠ v a b := by
    by_contra! h
    exact hne (funext fun i => funext (h i))
  have hp : 0 < ∑ i, ∑ j, (u i j - v i j)^2 := by
    apply sum_pos' (fun i _ => sum_nonneg fun j _ => sq_nonneg _)
    exact ⟨a, mem_univ _, sum_pos' (fun j _ => sq_nonneg _)
      ⟨b, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hab)⟩⟩
  have hid : (∑ i, ∑ j, (u i j - v i j)^2) =
      2 * energy u + 2 * energy v - 4 * energy z := by
    unfold energy
    simp only [Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have := congrArg (fun t : ℝ => t^2) (hm i j)
    nlinarith only [this]
  linarith

private def positiveSet (w : V → V → ℝ) : Finset (V × V) :=
  univ.filter (fun e => w e.1 e.2 ≠ 0)

lemma fiber_extreme (S : Set (V → V → ℝ)) (hc : IsCompact S)
    (hn : S.Nonempty) (h0 : ∀ w ∈ S, ∀ i j, 0 ≤ w i j) :
    ∃ z ∈ S, (∀ w ∈ S, (∀ i j, z i j = 0 → w i j = 0) → ∀ i j, w i j = 0 → z i j = 0) ∧
      (∀ u ∈ S, ∀ v ∈ S, (∀ i j, u i j + v i j = 2 * z i j) → u = v) := by
  let : Nonempty S := hn.to_subtype
  let f : S → ℕ := fun w => (positiveSet w.val).card
  let m := Function.argmin f
  let Z := {w : V → V → ℝ | ∀ i j, m.val i j = 0 → w i j = 0}
  have hclosed : IsClosed Z := by
    simp only [Z, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply_apply i j) continuous_const
  have hcont : Continuous (energy (V := V)) := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_apply_apply i j).pow 2
  obtain ⟨z, ⟨hzS, hzZ⟩, hmax⟩ := (hc.inter_right hclosed).exists_isMaxOn
    ⟨m.val, m.property, fun _ _ h => h⟩ hcont.continuousOn
  refine ⟨z, hzS, ?_, ?_⟩
  · intro w hw hs i j hij
    have hsub : positiveSet w ⊆ positiveSet m.val := by
      intro e he
      simp [positiveSet] at he ⊢
      exact fun h => he (hs _ _ (hzZ _ _ h))
    have heq := Finset.eq_of_subset_of_card_le hsub (Function.argmin_le f ⟨w, hw⟩)
    apply hzZ i j
    have hne : (i,j) ∉ positiveSet w := by simp [positiveSet, hij]
    rw [heq] at hne
    simpa [positiveSet, m] using hne
  · intro u hu v hv hm
    have hzero (i j : V) (hij : m.val i j = 0) : u i j = 0 ∧ v i j = 0 := by
      constructor <;> linarith only [hm i j, hzZ i j hij, h0 u hu i j, h0 v hv i j]
    have hu' : energy u ≤ energy z := isMaxOn_iff.mp hmax u ⟨hu, fun i j h => (hzero i j h).1⟩
    have hv' : energy v ≤ energy z := isMaxOn_iff.mp hmax v ⟨hv, fun i j h => (hzero i j h).2⟩
    by_contra hne
    linarith only [hu', hv', energy_strict hm hne]

private lemma cost_midpoint {u v : V → V → ℝ} (h : ∀ i j, u i j + v i j = 2 * z i j) :
    cost u + cost v = 2 * cost z := by
  unfold cost deg
  rw [← add_div, ← mul_div_assoc]
  simp only [← sum_add_distrib, h, Finset.mul_sum]

/-- An optimum with the secondary, support and extremality conditions exists
whenever the degree-penalty LP is feasible. -/
theorem PenaltyFeasible.exists_optimal {y : V → V → ℝ} (hy : PenaltyFeasible x y) :
    ∃ z, PenaltyOptimal x z := by
  let F := {w | PenaltyFeasible x w}
  have hF : IsCompact F := penalty_compact x
  obtain ⟨a, ha, hp⟩ := hF.exists_isMinOn ⟨y, hy⟩ cont_penalty.continuousOn
  let P := F ∩ {w | penalty w ≤ penalty a}
  have hP : IsCompact P := hF.inter_right (isClosed_le cont_penalty continuous_const)
  obtain ⟨b, hb, hc⟩ := hP.exists_isMinOn ⟨a, ha, le_refl (penalty a)⟩ cont_cost.continuousOn
  let S := P ∩ {w | cost w ≤ cost b}
  have hS : IsCompact S := hP.inter_right (isClosed_le cont_cost continuous_const)
  obtain ⟨z, hz, hmin, hext⟩ := fiber_extreme S hS ⟨b, hb, le_refl (cost b)⟩ fun _ hw => hw.1.1.nonneg
  have hprim (w : V → V → ℝ) (hw : PenaltyFeasible x w) : penalty z ≤ penalty w :=
    le_trans hz.1.2 (isMinOn_iff.mp hp w hw)
  have hsec (w : V → V → ℝ) (hw : PenaltyFeasible x w) (hw' : penalty w ≤ penalty z) :
      cost z ≤ cost w :=
    le_trans hz.2 (isMinOn_iff.mp hc w ⟨hw, hw'.trans hz.1.2⟩)
  have hm (w : V → V → ℝ) (hw : PenaltyFeasible x w) (hw' : penalty w ≤ penalty z)
      (hw'' : cost w ≤ cost z) : w ∈ S := ⟨⟨hw, hw'.trans hz.1.2⟩, hw''.trans hz.2⟩
  refine ⟨z, hz.1.1, hprim, hsec, fun w hw hw' hw'' => hmin w (hm w hw hw' hw''), ?_⟩
  intro u v hu hv havg hpen
  have hpu : penalty u ≤ penalty z := by linarith only [hprim v hv, hpen]
  have hpv : penalty v ≤ penalty z := by linarith only [hprim u hu, hpen]
  have hcu : cost u ≤ cost z := by linarith only [hsec v hv hpv, cost_midpoint havg]
  have hcv : cost v ≤ cost z := by linarith only [hsec u hu hpu, cost_midpoint havg]
  exact hext u (hm u hu hpu hcu) v (hm v hv hpv hcv) havg

/-- The degree-penalty optimum satisfies the full numerical budget of
Theorem 3.1. Integrality of the degrees is a separate assertion. -/
theorem exists_penalty_optimal [DecidableEq V] {G : SimpleGraph V}
    (hn : 4 ≤ Fintype.card V) (hx : Feasible G x) (hc : Capped x) :
    ∃ z, PenaltyOptimal x z ∧ penalty z ≤ 2 * (cost x - (Fintype.card V : ℝ)) := by
  obtain ⟨y, hy, hbound⟩ := exists_penalty hn hx hc
  obtain ⟨z, hz⟩ := hy.exists_optimal
  exact ⟨z, hz, (hz.optimal y hy).trans hbound⟩

/-- An optimum chosen with the second tie-break cannot have a low-low
edge incident to a vertex whose new degree exceeds two. -/
theorem PenaltyOptimal.low_degree (hz : PenaltyOptimal x z) {i j : V} (hne : i ≠ j)
    (hi : deg x i < 3) (hj : deg x j < 3) (hp : 0 < z i j) : deg z i ≤ 2 := by
  by_contra! hd
  let e := min (deg z i - 2) (z i j)
  have he : 0 < e := lt_min (by linarith) hp
  have he1 : e ≤ deg z i - 2 := min_le_left _ _
  have he2 : e ≤ z i j := min_le_right _ _
  let w := fun a b => z a b - (if a = i ∧ b = j then e else 0) -
    (if a = j ∧ b = i then e else 0)
  have hwdeg (a : V) :
      deg w a = deg z a - (if a = i then e else 0) - (if a = j then e else 0) := by
    by_cases ha : a = i <;> by_cases hb : a = j <;>
      simp [w, deg, sum_sub_distrib, ha, hb, hne, hne.symm]
  have hwle (a b : V) : w a b ≤ z a b := by
    unfold w
    split_ifs <;> linarith only [he]
  have hw0 (a b : V) : 0 ≤ w a b := by
    unfold w
    split_ifs with h1 h2 h3
    · exact (hne (h1.1.symm.trans h2.1)).elim
    · rw [h1.1, h1.2]
      linarith
    · rw [h3.1, h3.2, hz.symm j i]
      linarith
    · simpa using hz.nonneg a b
  have hw : PenaltyFeasible x w := by
    refine ⟨hw0, ?_, fun a b => (hwle a b).trans (hz.capped a b), ?_, ?_, ?_⟩
    · intro a b
      unfold w
      simp only [hz.symm a b, and_comm]
      ring
    · intro a b h
      exact le_antisymm ((hwle a b).trans_eq (hz.support a b h)) (hw0 a b)
    · intro a ha
      have h1 : a ≠ i := fun h => by subst a; linarith
      have h2 : a ≠ j := fun h => by subst a; linarith
      simpa [hwdeg, h1, h2] using hz.high a ha
    · intro a b c ab ac bc la lb lc
      exact (add_le_add (add_le_add (hwle a b) (hwle b c)) (hwle c a)).trans
        (hz.tri a b c ab ac bc la lb lc)
  have hpen : penalty w ≤ penalty z := by
    have hlocal (a : V) : |deg w a - 2| ≤
        |deg z a - 2| - (if a = i then e else 0) + (if a = j then e else 0) := by
      rw [hwdeg]
      by_cases h1 : a = i
      · subst a
        simp only [↓reduceIte, hne, sub_zero, add_zero]
        rw [abs_of_nonneg (by linarith : 0 ≤ deg z i - e - 2),
          abs_of_nonneg (by linarith : 0 ≤ deg z i - 2)]
        linarith
      · by_cases h2 : a = j
        · subst a
          simp only [h1, ↓reduceIte, sub_zero]
          have h := abs_sub_abs_le_abs_sub (deg z j - e - 2) (deg z j - 2)
          rw [show deg z j - e - 2 - (deg z j - 2) = -e by ring,
            abs_neg, abs_of_pos he] at h
          linarith
        · simp [h1, h2]
    refine (sum_le_sum fun a _ => hlocal a).trans_eq ?_
    simp [penalty, sum_add_distrib, sum_sub_distrib]
  have hcost : cost w < cost z := by
    unfold cost
    simp_rw [hwdeg]
    rw [sum_sub_distrib, sum_sub_distrib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    linarith
  exact hcost.not_ge (hz.secondary w hw hpen)


end
end Gap
