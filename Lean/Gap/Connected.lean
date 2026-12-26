import Gap.Ratio
import Gap.Lift
import Gap.Theta
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connected instances and a doubled spanning tree

The cut relaxation and the tour model are feasible exactly on connected
nonempty graphs. A shortest-path predecessor tree with every edge doubled
gives the claimed floor whenever the optimum LP is sufficiently large.
-/
noncomputable section

namespace Gap
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {x : V → V → ℝ} {t : V → V → ℕ}

/-- A disconnected component would define a nontrivial cut of zero cost. -/
theorem Feasible.connected (hx : Feasible G x) (hn : 1 ≤ Fintype.card V) :
    G.Connected := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  refine ⟨?_⟩
  intro u v
  by_contra h
  let S := univ.filter fun w => G.Reachable u w
  have hu : u ∈ S := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hv : v ∉ S := fun hv => h (mem_filter.mp hv).2
  have hcut := hx.cuts S ⟨_, hu⟩ (by intro he; exact hv (by simp [he]))
  have hzero : cut x S = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    apply hx.supp i j
    intro hij
    exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,
      ((mem_filter.mp hi).2).trans hij.reachable⟩)
  linarith

/-- All internal edge multiplicities contribute twice to the degree sum on a shore. -/
theorem Tour.cut_even (ht : Tour G t) (S : Finset V) : Even (cut t S) := by
  let f := Fintype.equivFin V
  let d := fun i j => if f i < f j then t i j else 0
  have he (i j : V) : t i j = d i j + d j i := by
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · simp [d, h, not_lt.mpr h.le]
    · obtain rfl := f.injective h
      simp [d, ht.supp i i (by simp)]
    · simp [d, h, not_lt.mpr h.le, ht.symm j i]
  have hi : Even (∑ i ∈ S, ∑ j ∈ S, t i j) := by
    refine ⟨∑ i ∈ S, ∑ j ∈ S, d i j, ?_⟩
    simp only [he, sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => d j i)]
  have hall : Even ((∑ i ∈ S, ∑ j ∈ S, t i j) + cut t S) := by
    simp only [cut, ← sum_add_distrib, sum_add_sum_compl]
    exact even_sum _ (fun i _ => ht.even i)
  exact (Nat.even_add.mp hall).mp hi

/-- Every integer tour yields an LP point of precisely the same cost. -/
theorem Tour.feasible (ht : Tour G t) : Feasible G (fun i j => (t i j : ℝ)) := by
  refine ⟨fun i j => by rw [ht.symm i j], fun _ _ => by positivity,
    fun i j hij => by rw [ht.supp i j hij, Nat.cast_zero], ?_⟩
  intro S hs hp
  have hpos := ht.conn S hs hp
  have hev := Nat.even_iff.mp (ht.cut_even S)
  have h : 2 ≤ cut t S := by omega
  simpa [cut] using (Nat.cast_le (α := ℝ)).mpr h

theorem Tour.LP_le (ht : Tour G t) : LP G ≤ length t := by
  simpa [cost, length, deg] using ht.feasible.LP_le

/-- For each vertex except the root, choose the first edge of a shortest
walk to the root. Distance strictly decreases along each chosen edge. -/
theorem doubled_tree (hg : G.Connected) :
    ∃ t, Tour G t ∧ length t = 2 * ((Fintype.card V : ℝ) - 1) := by
  classical
  obtain ⟨r⟩ := hg.nonempty
  have hw (u : V) : ∃ n : ℕ, ∃ w : G.Walk u r, w.length = n := by
    obtain ⟨w⟩ := hg u r
    exact ⟨_, w, rfl⟩
  let d (u : V) := Nat.find (hw u)
  let E := {u : V // u ≠ r}
  let a := fun i : E => i.val
  have down (i : E) : ∃ j, G.Adj (a i) j ∧ d j < d (a i) := by
    rcases i with ⟨u, hu⟩
    change ∃ j, G.Adj u j ∧ d j < d u
    obtain ⟨w, hw'⟩ : ∃ w : G.Walk u r, w.length = d u := Nat.find_spec (hw u)
    cases w with
    | nil => exact absurd rfl hu
    | @cons _ v _ huv w =>
      have h : d v ≤ w.length := Nat.find_min' (hw v) ⟨w, rfl⟩
      exact ⟨v, huv, by rw [SimpleGraph.Walk.length_cons] at hw'; omega⟩
  choose b hb hd using down
  let m : E → ℕ := fun _ => 2
  have ht := Labelled.matrix_tour a b m hb
    (fun v => even_sum m (fun _ _ => even_two)) r d hd (fun v hv => ⟨⟨v, hv⟩, rfl, by decide⟩)
  refine ⟨_, ht, ?_⟩
  have hc : Fintype.card E = Fintype.card V - 1 := by
    rw [show Fintype.card E = Fintype.card V - Fintype.card {u : V // u = r} from
      Fintype.card_subtype_compl (fun u => u = r)]
    simp
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [Labelled.matrix_length, show m = fun _ : E => 2 from rfl]
  simp [hc, Nat.cast_sub hn, mul_comm]

theorem feasible_iff_connected (hn : 2 ≤ Fintype.card V) :
    (∃ x, Feasible G x) ↔ G.Connected := by
  constructor
  · rintro ⟨x, hx⟩
    exact hx.connected (by omega)
  · intro hg
    obtain ⟨t, ht, _⟩ := doubled_tree hg
    exact ⟨_, ht.feasible⟩

theorem tour_iff_connected (hn : 2 ≤ Fintype.card V) :
    (∃ t, Tour G t) ↔ G.Connected := by
  constructor
  · rintro ⟨t, ht⟩
    exact ht.feasible.connected (by omega)
  · intro hg
    obtain ⟨t, ht, _⟩ := doubled_tree hg
    exact ⟨_, ht⟩

/-- This identifies the domain of the supremum directly using Mathlib connectivity. -/
theorem ratios_eq_connected
    (P : ∀ {W : Type} [Fintype W] [DecidableEq W], SimpleGraph W → Prop) :
    ratios P = {r | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (H : SimpleGraph W), 4 ≤ Fintype.card W ∧ H.Connected ∧ P H ∧ tsp H / LP H = r} := by
  ext r
  constructor
  · rintro ⟨W, _, _, H, hn, hx, hp, he⟩
    exact ⟨W, inferInstance, inferInstance, H, hn, (feasible_iff_connected (by omega)).mp hx,
      hp, he⟩
  · rintro ⟨W, _, _, H, hn, hg, hp, he⟩
    exact ⟨W, inferInstance, inferInstance, H, hn, (feasible_iff_connected (by omega)).mpr hg,
      hp, he⟩

theorem LP_le_tsp (hg : G.Connected) : LP G ≤ tsp G := by
  obtain ⟨t, ht, _⟩ := doubled_tree hg
  obtain ⟨w, hw, he⟩ := tsp_attained ⟨t, ht⟩
  exact he ▸ hw.LP_le

theorem tsp_le_twice_card_sub_one (hg : G.Connected) :
    tsp G ≤ 2 * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨t, ht, he⟩ := doubled_tree hg
  exact ht.tsp_le.trans he.le

theorem tsp_le_twice_LP_sub_one (hn : 2 ≤ Fintype.card V) (hx : ∃ x, Feasible G x) :
    tsp G ≤ 2 * (LP G - 1) := by
  have hg := (feasible_iff_connected hn).mp hx
  linarith [card_le_LP hn hx, tsp_le_twice_card_sub_one hg]

theorem double_bound : IsBound 2 := by
  intro W _ _ H y hn hy
  obtain ⟨t, ht, he⟩ := doubled_tree (hy.connected (by omega))
  exact ⟨t, ht, by linarith [hy.card_le (by omega)]⟩

theorem integralityRatio_le_two
    (P : ∀ {W : Type} [Fintype W] [DecidableEq W], SimpleGraph W → Prop) :
    integralityRatio P ≤ 2 := by
  apply Real.sSup_le _ (by norm_num)
  rintro _ ⟨W, _, _, H, hn, hx, _, rfl⟩
  have hn' : 2 ≤ Fintype.card W := by omega
  exact (div_le_iff₀ (LP_pos hn' hx)).mpr (by linarith [tsp_le_twice_LP_sub_one hn' hx])

/-- Theorem 0.1 for arbitrary connected graphs above the doubled-tree threshold.
The order restriction can be dropped if connectivity is given. -/
theorem large_LP_floor_connected (hg : G.Connected)
    (hlarge : 3 * ((Fintype.card V : ℝ) - 1) / 2 + 1 ≤ LP G) :
    tsp G ≤ (⌊4 * (LP G - 1) / 3⌋ : ℤ) := by
  obtain ⟨t, ht, he⟩ := doubled_tree hg
  exact ht.tsp_le.trans (ht.le_floor (by linarith))

theorem large_LP_floor (hn : 4 ≤ Fintype.card V) (hx : ∃ x, Feasible G x)
    (hlarge : 3 * ((Fintype.card V : ℝ) - 1) / 2 + 1 ≤ LP G) :
    tsp G ≤ (⌊4 * (LP G - 1) / 3⌋ : ℤ) :=
  large_LP_floor_connected ((feasible_iff_connected (by omega)).mp hx) hlarge

/-- For arbitrary finite simple graphs, the supremum itself gives a
uniform comparison. The doubled-tree bound supplies boundedness above. -/
theorem ratio_isBound : IsBound (integralityRatio (fun _ => True)) := by
  let allGraphs : ∀ {W : Type} [Fintype W] [DecidableEq W], SimpleGraph W → Prop :=
    fun _ => True
  have hb : BddAbove (ratios allGraphs) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨W, _, _, H, hn, hx, _, rfl⟩
    have hn' : 2 ≤ Fintype.card W := by omega
    exact (div_le_iff₀ (LP_pos hn' hx)).mpr (by linarith [tsp_le_twice_LP_sub_one hn' hx])
  intro W _ _ H y hn hy
  have hn' : 2 ≤ Fintype.card W := by omega
  have hg := hy.connected (by omega)
  have hp : 0 < LP H := LP_pos hn' ⟨y, hy⟩
  have hr : tsp H / LP H ≤ integralityRatio allGraphs :=
    le_csSup hb ⟨W, inferInstance, inferInstance, H, hn, ⟨y, hy⟩, trivial, rfl⟩
  have hpos : 0 ≤ integralityRatio allGraphs :=
    (div_nonneg (hp.le.trans (LP_le_tsp hg)) hp.le).trans hr
  obtain ⟨t, ht, he⟩ := tsp_attained ((tour_iff_connected hn').mpr hg)
  refine ⟨t, ht, ?_⟩
  rw [he]
  exact ((div_le_iff₀ hp).mp hr).trans (mul_le_mul_of_nonneg_left hy.LP_le hpos)

/-- Unconditional bounds on the supremum for the unrestricted class. -/
theorem unrestricted_ratio_bounds :
    4 / 3 ≤ integralityRatio (fun _ => True) ∧ integralityRatio (fun _ => True) ≤ 2 :=
  ⟨Theta.lower_bound ratio_isBound, integralityRatio_le_two _⟩

end Gap
