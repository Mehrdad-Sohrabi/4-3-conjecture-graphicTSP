import Gap.FourThirds

/-!
A separate statement of the graphic TSP conjecture. Neither the predicates nor
the objectives in this section reference a definition from the proof project.
A row lists the edges incident to one vertex. Summing all rows counts each
undirected edge twice. Tours may traverse an edge more than once.
-/
noncomputable section
open Finset
namespace GraphicStatementCheck

variable {V : Type} [Fintype V] [DecidableEq V]

def fractional (G : SimpleGraph V) (x : V → V → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧
  (∀ i j, x i j = x j i) ∧
  (∀ i j, ¬ G.Adj i j → x i j = 0) ∧
  ∀ S : Finset V, S.Nonempty → S ≠ univ → 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j

def eulerian (G : SimpleGraph V) (m : V → V → ℕ) : Prop :=
  (∀ i j, m i j = m j i) ∧
  (∀ i j, ¬ G.Adj i j → m i j = 0) ∧
  (∀ i, Even (∑ j, m i j)) ∧
  ∀ S : Finset V, S.Nonempty → S ≠ univ → 0 < ∑ i ∈ S, ∑ j ∈ Sᶜ, m i j

def relaxation (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ x, fractional G x ∧ (∑ i, ∑ j, x i j) / 2 = r}

def optimum (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ m, eulerian G m ∧ ((∑ i, ∑ j, m i j : ℕ) : ℝ) / 2 = r}

def possibleRatios : Set ℝ :=
  {r | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W),
    2 ≤ Fintype.card W ∧ G.Connected ∧ optimum G / relaxation G = r}

variable {G : SimpleGraph V}

theorem fractional_iff (x : V → V → ℝ) : fractional G x ↔ Gap.Feasible G x :=
  ⟨fun h => ⟨h.2.1,h.1,h.2.2.1,h.2.2.2⟩, fun h => ⟨h.nonneg,h.symm,h.supp,h.cuts⟩⟩

theorem eulerian_iff (m : V → V → ℕ) : eulerian G m ↔ Gap.Tour G m :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩, fun h => ⟨h.symm,h.supp,h.even,h.conn⟩⟩

theorem relaxation_eq (H : SimpleGraph V) : relaxation H = Gap.LP H := by
  unfold relaxation Gap.LP
  apply congrArg sInf
  ext r
  simp only [Set.mem_ofPred_eq, fractional_iff, Gap.cost, Gap.deg]

theorem optimum_eq (H : SimpleGraph V) : optimum H = Gap.tsp H := by
  unfold optimum Gap.tsp
  apply congrArg sInf
  ext r
  simp only [Set.mem_ofPred_eq, eulerian_iff, Gap.length, Gap.deg]

/-- Every feasible fractional solution admits an integral tour.
The statement needs no side condition on the graph or the support of x. -/
theorem pointwise {x : V → V → ℝ} (hn : 4 ≤ Fintype.card V) (hx : fractional G x) :
    ∃ m, eulerian G m ∧
      3 * (((∑ i, ∑ j, m i j : ℕ) : ℝ) / 2) ≤ 4 * ((∑ i, ∑ j, x i j) / 2 - 1) := by
  obtain ⟨m, hm, hc⟩ := Gap.graphic_tsp_tour hn ((fractional_iff x).mp hx)
  exact ⟨m, (eulerian_iff m).mpr hm, hc⟩

theorem finite_floor (hn : 4 ≤ Fintype.card V) (hg : G.Connected) :
    optimum G ≤ (⌊4 * (relaxation G - 1) / 3⌋ : ℤ) := by
  rw [optimum_eq, relaxation_eq]
  exact Gap.graphic_tsp_floor hn hg

/-- Positivity and actual attainment exclude degenerate infima. -/
theorem attained (hn : 2 ≤ Fintype.card V) (hg : G.Connected) :
    0 < relaxation G ∧
    (∃ x, fractional G x ∧ (∑ i, ∑ j, x i j) / 2 = relaxation G) ∧
    (∃ m, eulerian G m ∧ ((∑ i, ∑ j, m i j : ℕ) : ℝ) / 2 = optimum G) := by
  have hf := (Gap.feasible_iff_connected hn).mpr hg
  obtain ⟨x,hx,ex⟩ := Gap.LP_attained hf
  obtain ⟨m,hm,em⟩ := Gap.tsp_attained ((Gap.tour_iff_connected hn).mpr hg)
  rw [relaxation_eq, optimum_eq]
  exact ⟨Gap.LP_pos hn hf, ⟨x,(fractional_iff x).mpr hx,ex⟩, ⟨m,(eulerian_iff m).mpr hm,em⟩⟩

theorem strict_upper (hn : 2 ≤ Fintype.card V) (hg : G.Connected) :
    optimum G < (4 / 3 : ℝ) * relaxation G := by
  apply (div_lt_iff₀ (attained hn hg).1).mp
  rw [optimum_eq, relaxation_eq]
  exact Gap.graphic_tsp_strict hn hg

/-- The sharp value is a supremum over all finite connected simple graphs of
order at least two. This includes small graphs and imposes no degree bounds. -/
theorem exact_ratio :
    sSup possibleRatios = 4 / 3 ∧ (4 / 3 : ℝ) ∉ possibleRatios := by
  have h : possibleRatios = Gap.connectedRatiosFrom 2 := by
    ext r
    simp only [possibleRatios, Gap.connectedRatiosFrom, Set.mem_ofPred_eq, optimum_eq, relaxation_eq]
  rw [h]
  exact Gap.all_orders_ratio

#print axioms pointwise
#print axioms finite_floor
#print axioms attained
#print axioms strict_upper
#print axioms exact_ratio
end GraphicStatementCheck
