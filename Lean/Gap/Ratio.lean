import Gap.Common

/-!
# The two optimum values and the actual integrality ratio

Both optima use infima in ℝ. We prove attainment, so the supremum of
the individual ratios can be identified with the least uniform constant
in a tour bound against arbitrary feasible points. Only feasible instances
on at least four vertices enter the ratio set.
-/

noncomputable section
namespace Gap
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {x : V → V → ℝ} {t : V → V → ℕ}

def LP (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ x, Feasible G x ∧ cost x = r}

def tsp (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ t, Tour G t ∧ length t = r}

private theorem feasible_closed (G : SimpleGraph V) : IsClosed {x | Feasible G x} := by
  apply isClosed_of_closure_subset
  intro z hz
  have ev (i j : V) : Continuous (fun w : V → V → ℝ => w i j) := continuous_apply_apply i j
  have cl {s : Set (V → V → ℝ)} (hs : IsClosed s) (h : ∀ w, Feasible G w → w ∈ s) :
      z ∈ s := closure_minimal (fun w hw => h w hw) hs hz
  constructor
  · intro i j
    exact cl (isClosed_eq (ev i j) (ev j i)) fun _ h => h.symm i j
  · intro i j
    exact cl (isClosed_le (continuous_const (y := 0)) (ev i j)) fun _ h => h.nonneg i j
  · intro i j hij
    exact cl (isClosed_eq (ev i j) (continuous_const (y := 0))) fun _ h => h.supp i j hij
  · intro S hne hp
    have hc : Continuous (fun w : V → V → ℝ => cut w S) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ev i j
    exact cl (isClosed_le (continuous_const (y := 2)) hc) fun _ h => h.cuts S hne hp

omit [DecidableEq V] in
private theorem cost_continuous : Continuous (cost (V := V)) :=
  (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_apply_apply i j).div_const _

theorem Feasible.cost_nonneg (hx : Feasible G x) : 0 ≤ cost x :=
  div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => hx.nonneg i j) (by norm_num)

theorem Feasible.LP_le (hx : Feasible G x) : LP G ≤ cost x := by
  apply csInf_le _ (show cost x ∈ {r : ℝ | ∃ y, Feasible G y ∧ cost y = r} from ⟨x,hx,rfl⟩)
  exact ⟨0, fun _ ⟨_, hy, he⟩ => he ▸ hy.cost_nonneg⟩

/-- Every lower level set is compact, even when bridges are present. -/
theorem feasible_sublevel_compact (G : SimpleGraph V) (c : ℝ) :
    IsCompact {x | Feasible G x ∧ cost x ≤ c} := by
  refine (isCompact_Icc (a := (0 : V → V → ℝ)) (b := fun _ _ => 2 * c)).of_isClosed_subset
    ((feasible_closed G).inter (isClosed_le cost_continuous continuous_const)) ?_
  rintro x ⟨hx, hc⟩
  refine ⟨hx.nonneg, ?_⟩
  intro i j
  have hrow : x i j ≤ deg x i := single_le_sum (fun k _ => hx.nonneg i k) (mem_univ _)
  have htot : deg x i ≤ ∑ k, deg x k :=
    single_le_sum (fun k _ => sum_nonneg (fun l _ => hx.nonneg k l)) (mem_univ _)
  change x i j ≤ 2 * c
  unfold cost at hc
  linarith

theorem LP_attained (hx : ∃ x, Feasible G x) : ∃ x, Feasible G x ∧ cost x = LP G := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, ⟨hy, hc⟩, hmin⟩ := (feasible_sublevel_compact G (cost x)).exists_isMinOn
    ⟨x, hx, le_rfl⟩ cost_continuous.continuousOn
  have hleast : IsLeast {r : ℝ | ∃ w, Feasible G w ∧ cost w = r} (cost y) := by
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rcases le_total (cost z) (cost x) with h | h
    · exact hmin (show z ∈ {w | Feasible G w ∧ cost w ≤ cost x} from ⟨hz,h⟩)
    · exact hc.trans h
  exact ⟨y, hy, hleast.csInf_eq.symm⟩

theorem card_le_LP (hn : 2 ≤ Fintype.card V) (hx : ∃ x, Feasible G x) :
    (Fintype.card V : ℝ) ≤ LP G := by
  obtain ⟨x, hx, he⟩ := LP_attained hx
  rw [← he]
  exact hx.card_le hn

theorem LP_pos (hn : 2 ≤ Fintype.card V) (hx : ∃ x, Feasible G x) : 0 < LP G := by
  apply lt_of_lt_of_le _ (card_le_LP hn hx)
  exact_mod_cast (show 0 < Fintype.card V by omega)

omit [DecidableEq V] in
theorem length_nonneg (t : V → V → ℕ) : 0 ≤ length t := by unfold length; positivity

theorem Tour.length_nat (ht : Tour G t) : ∃ n : ℕ, length t = (n : ℝ) := by
  obtain ⟨n, he⟩ := Finset.even_sum (s := univ) (deg t) (fun i _ => ht.even i)
  exact ⟨n, by simp [length, he]⟩

theorem Tour.le_floor (ht : Tour G t) {r : ℝ} (hb : length t ≤ r) :
    length t ≤ (⌊r⌋ : ℤ) := by
  obtain ⟨n, hn⟩ := ht.length_nat
  rw [hn] at hb ⊢
  have h : (n : ℤ) ≤ ⌊r⌋ := Int.le_floor.mpr (by simpa using hb)
  exact_mod_cast h

theorem Tour.length_le_floor (ht : Tour G t) (hb : 3 * length t ≤ 4 * (cost x - 1)) :
    length t ≤ (⌊4 * (cost x - 1) / 3⌋ : ℤ) := ht.le_floor (by linarith)

theorem Tour.tsp_le (ht : Tour G t) : tsp G ≤ length t := by
  apply csInf_le _ (show length t ∈ {r : ℝ | ∃ u, Tour G u ∧ length u = r} from ⟨t,ht,rfl⟩)
  exact ⟨0, fun _ ⟨u, _, he⟩ => he ▸ length_nonneg u⟩

theorem tsp_attained (ht : ∃ t, Tour G t) : ∃ t, Tour G t ∧ length t = tsp G := by
  classical
  obtain ⟨t, ht⟩ := ht
  obtain ⟨n, hn⟩ := ht.length_nat
  have hex : ∃ k : ℕ, ∃ u, Tour G u ∧ length u = k := ⟨n, t, ht, hn⟩
  obtain ⟨u, hu, hu'⟩ := Nat.find_spec hex
  have hleast : IsLeast {r : ℝ | ∃ w, Tour G w ∧ length w = r} (length u) := by
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨m, hm⟩ := hw.length_nat
    rw [hu', hm]
    exact_mod_cast (show Nat.find hex ≤ m from Nat.find_min' hex ⟨w, hw, hm⟩)
  exact ⟨u, hu, hleast.csInf_eq.symm⟩

/-- The floor in Theorem 0.1 can be taken after minimizing the LP. -/
theorem tsp_le_floor_of_tour_bound (hx : ∃ x, Feasible G x)
    (hb : ∀ x, Feasible G x → ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (cost x - 1)) :
    tsp G ≤ (⌊4 * (LP G - 1) / 3⌋ : ℤ) := by
  obtain ⟨y, hy, he⟩ := LP_attained hx
  obtain ⟨t, ht, hc⟩ := hb y hy
  rw [← he]
  exact ht.tsp_le.trans (ht.length_le_floor hc)

variable (P : ∀ {W : Type} [Fintype W] [DecidableEq W], SimpleGraph W → Prop)

/-- Uniform comparison against every feasible vector in a graph class. -/
def UniformBound (r : ℝ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (y : W → W → ℝ),
    4 ≤ Fintype.card W → Feasible H y → P H → ∃ t, Tour H t ∧ length t ≤ r * cost y

def ratios : Set ℝ := {r | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (H : SimpleGraph W), 4 ≤ Fintype.card W ∧ (∃ y, Feasible H y) ∧ P H ∧ tsp H / LP H = r}

def integralityRatio : ℝ := sSup (ratios P)

/-- A sharp positive uniform comparison is the supremum of the individual
optimal tour to optimal LP ratios. The lower hypothesis implies nonemptiness. -/
theorem integralityRatio_eq_of_sharp {q : ℝ} (hq : 0 < q)
    (upper : UniformBound P q) (lower : ∀ r, UniformBound P r → q ≤ r) :
    integralityRatio P = q := by
  have hne : (ratios P).Nonempty := by
    by_contra he
    apply hq.not_ge
    apply lower 0
    intro W _ _ H y hn hy hP
    exact False.elim (he ⟨_, W, inferInstance, inferInstance, H, hn, ⟨y, hy⟩, hP, rfl⟩)
  have hle : ∀ r ∈ ratios P, r ≤ q := by
    rintro _ ⟨W, _, _, H, hn, hex, hP, rfl⟩
    obtain ⟨y, hy, he⟩ := LP_attained hex
    obtain ⟨t, ht, hc⟩ := upper H y hn hy hP
    apply (div_le_iff₀ (LP_pos (by omega) hex)).mpr
    rw [← he]
    exact ht.tsp_le.trans hc
  have hb : BddAbove (ratios P) := ⟨q, hle⟩
  refine le_antisymm (csSup_le hne hle) (lower _ ?_)
  intro W _ _ H y hn hy hP
  have hr : tsp H / LP H ≤ integralityRatio P :=
    le_csSup hb ⟨W, inferInstance, inferInstance, H, hn, ⟨y, hy⟩, hP, rfl⟩
  have hp : 0 < LP H := LP_pos (by omega) ⟨y, hy⟩
  obtain ⟨t, ht, _⟩ := upper H y hn hy hP
  obtain ⟨u, hu, he⟩ := tsp_attained ⟨t, ht⟩
  have h0 : 0 ≤ tsp H := he ▸ length_nonneg u
  have hnr : 0 ≤ integralityRatio P := (div_nonneg h0 hp.le).trans hr
  refine ⟨u, hu, ?_⟩
  rw [he]
  exact ((div_le_iff₀ hp).mp hr).trans (mul_le_mul_of_nonneg_left hy.LP_le hnr)

theorem integralityRatio_eq (upper : UniformBound P (4 / 3))
    (lower : ∀ r, UniformBound P r → 4 / 3 ≤ r) : integralityRatio P = 4 / 3 :=
  integralityRatio_eq_of_sharp P (by norm_num) upper lower

end Gap
