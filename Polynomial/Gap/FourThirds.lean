import Gap.JoinCase
import Gap.SourceCubicFare
import Gap.EarSproutLayout
import Gap.AdaptiveRatio

/-!
# The graphic subtour LP has integrality ratio 4/3

The input is an undirected simple graph, with one unit of cost per
traversal. The LP has nonnegativity and cut constraints, without
degree equalities. See `Gap.Feasible` and `Gap.Tour`.

The three lemmas below discharge all arguments of `rounding_of_prices`.
-/
noncomputable section
namespace Gap
open Finset Ear Ear.Wiring Links Contraction Slots
open scoped Classical

theorem augmented_layout : AugmentedLayout := by
  intro V _ _ G C hg hn r
  exact C.sprouted hg hn r

theorem two_cubic_price : TwoCubicPrice := by
  intro V _ _ G C X k p q i j hr hx ha hd ho hi hj hne dp dq hl
  exact X.cubic_fare hr hx ha hd ho hi hj hne dp dq hl

theorem protected_price : ProtectedPrice := by
  intro V _ _ G C X k ha hl ht
  obtain ⟨hd,hr,l,m,n,hout,hij,hp,hne,hsite⟩ := ht
  have hh : n ∈ X.outs k := by simp [hout]
  have hv := (mem_filter.mp hsite).1
  let p : ↥(fiber k) := ⟨X.a l,hv⟩
  let q : ↥(fiber k) := ⟨X.a n,(mem_filter.mp hh).2.1⟩
  have dp : (neigh (inside k) p).card = 2 := by
    rw [X.vertex_measure k Subset.rfl, X.inner_card k _ p.property]
    exact (mem_filter.mp hsite).2.2.1
  exact X.triple_price ha hl hr hd hout rfl hp.symm rfl hij
    (show p ≠ q from fun h => hne (congrArg Subtype.val h)) dp

/-- Theorem 13.1 for order at least four, with its full root saving. -/
theorem cover_rounding : CoverRounding :=
  rounding_of_prices augmented_layout two_cubic_price protected_price

/-- The upper bound directly in terms of the feasible point.
Connectivity follows from feasibility and the lower bound on the order. -/
theorem graphic_tsp_tour {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : V → V → ℝ} (hn : 4 ≤ Fintype.card V)
    (hx : Feasible G x) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (cost x - 1) :=
  of_blockBound (block_of_rounding cover_rounding) hn hx

/-- Theorem 0.1 of the draft. -/
theorem graphic_tsp_floor {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 4 ≤ Fintype.card V) (hg : G.Connected) :
    tsp G ≤ (⌊4 * (LP G - 1) / 3⌋ : ℤ) :=
  main_of_rounding cover_rounding hn hg

/-- The cost bound holds uniformly for every feasible fractional point. -/
theorem graphic_tsp_upper : IsBound (4 / 3) :=
  uniform_of_rounding cover_rounding

/-- Sharpness follows from the three equal paths in `Gap.Theta`. -/
theorem graphic_tsp_integrality_ratio :
    integralityRatio (fun _ => True) = 4 / 3 :=
  ratio_of_rounding cover_rounding

/-- Every individual ratio is strictly less than the supremum. -/
theorem graphic_tsp_strict {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 2 ≤ Fintype.card V) (hg : G.Connected) :
    tsp G / LP G < 4 / 3 :=
  strict_ratio_of_rounding cover_rounding hn hg

/-- The gap is unchanged by imposing an arbitrary minimum order. -/
theorem ratio_from {m : ℕ} (hm : 2 ≤ m) :
    sSup (connectedRatiosFrom m) = 4 / 3 ∧ (4 / 3 : ℝ) ∉ connectedRatiosFrom m :=
  ratio_from_of_rounding cover_rounding hm

/-- Including connected graphs on two and three vertices gives the same
supremum. No finite graph in the family attains it. -/
theorem all_orders_ratio :
    sSup (connectedRatiosFrom 2) = 4 / 3 ∧ (4 / 3 : ℝ) ∉ connectedRatiosFrom 2 :=
  ratio_from le_rfl

end Gap
