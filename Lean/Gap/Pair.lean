import Gap.Common

/-!
# Separating two low-degree vertices

A deletion leaves at least three components precisely when the remaining
vertices can be assigned three nonempty colors without a bichromatic edge.
The argument below handles an arbitrary nonempty deletion set and any
finite number of colors, and specializes to the low pair of Section 1.
-/

namespace Gap
open Finset

variable {V : Type} {G : SimpleGraph V}

/-- Deleting i and j cannot leave three nonempty mutually separated parts. -/
def PairSafe (G : SimpleGraph V) (i j : V) : Prop :=
  ∀ c : V → Fin 3,
    (∀ k, ∃ v, v ≠ i ∧ v ≠ j ∧ c v = k) →
    ∃ u v, u ≠ i ∧ u ≠ j ∧ v ≠ i ∧ v ≠ j ∧ G.Adj u v ∧ c u ≠ c v

variable [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- Each part sends at least two units to the deletion set D. -/
theorem Feasible.deletion_bound (hx : Feasible G x) {K : Type} [Fintype K]
    (D : Finset V) (hD : D.Nonempty) (c : V → K)
    (hused : ∀ k, ∃ v ∉ D, c v = k)
    (hsep : ∀ u ∉ D, ∀ v ∉ D, G.Adj u v → c u = c v) :
    2 * (Fintype.card K : ℝ) ≤ ∑ a ∈ D, deg x a := by
  classical
  let S := fun k => univ.filter fun v => v ∉ D ∧ c v = k
  let y := fun v => ∑ a ∈ D, x v a
  have hS (k : K) (v : V) : v ∈ S k ↔ v ∉ D ∧ c v = k := by simp [S]
  have part (k : K) : 2 ≤ ∑ v ∈ S k, y v := by
    obtain ⟨v,hv,hvk⟩ := hused k
    obtain ⟨a,ha⟩ := hD
    have hne : (S k).Nonempty := ⟨v, (hS k v).mpr ⟨hv,hvk⟩⟩
    have hproper : S k ≠ univ := by
      intro he
      have hmem : a ∈ S k := he ▸ mem_univ _
      exact ((hS k a).mp hmem).1 ha
    apply le_trans (hx.cuts _ hne hproper)
    refine sum_le_sum fun u hu => le_of_eq ?_
    unfold y
    symm
    apply sum_subset
    · intro b hb
      exact mem_compl.mpr fun hm => ((hS k b).mp hm).1 hb
    · intro b hb hbd
      apply hx.supp
      intro hadj
      obtain ⟨hud,huk⟩ := (hS k u).mp hu
      have hbk := (hsep u hud b hbd hadj).symm.trans huk
      exact (mem_compl.mp hb) ((hS k b).mpr ⟨hbd,hbk⟩)
  calc
    _ = ∑ _ : K, (2:ℝ) := by simp [mul_comm]
    _ ≤ ∑ k : K, ∑ v ∈ S k, y v := sum_le_sum fun k _ => part k
    _ = ∑ v : V, if v ∉ D then y v else 0 := by
      simp only [S, sum_filter, ite_and]
      rw [sum_comm]
      simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
    _ ≤ ∑ v : V, y v := by
      apply sum_le_sum
      intro v _
      split
      · exact le_rfl
      · exact sum_nonneg fun a _ => hx.nonneg v a
    _ = _ := by
      unfold y deg
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun v _ => hx.symm v a

theorem Feasible.pair_safe (hx : Feasible G x) {i j : V}
    (hi : deg x i < 3) (hj : deg x j < 3) : PairSafe G i j := by
  intro c hused
  by_contra! h
  have hbound : 2 * (Fintype.card (Fin 3) : ℝ) ≤ ∑ a ∈ ({i,j} : Finset V), deg x a := by
    apply hx.deletion_bound {i,j} (insert_nonempty _ _) c
    · intro k
      obtain ⟨v,hvi,hvj,hvk⟩ := hused k
      exact ⟨v, by simp [hvi,hvj], hvk⟩
    · intro u hu v hv hadj
      simp only [mem_insert, mem_singleton, not_or] at hu hv
      exact h u v hu.1 hu.2 hv.1 hv.2 hadj
  by_cases he : i = j
  · subst j
    norm_num at hbound
    linarith
  · rw [sum_insert (by simpa using he), sum_singleton] at hbound
    norm_num at hbound
    linarith

end Gap
