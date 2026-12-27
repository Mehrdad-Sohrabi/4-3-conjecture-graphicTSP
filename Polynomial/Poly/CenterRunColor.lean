import Poly.PairRunOdd
/-! # A two-color certificate of the full six-unit saving

On a bipartite member the parity of any open tour is fixed by the
colors of its terminals, irrespective of the choice of the weak row. -/
namespace Poly.PairRun
open Gap Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {a b : V} {u : V → V → ℕ}

def Coloring (G : SimpleGraph V) (S : Finset V) :=
  ∀ i j, G.Adj i j → (i ∈ S ↔ j ∉ S)

lemma color_length (ho : OpenTour G a b u) {S : Finset V} (hc : Coloring G S) :
    Gap.length u = ((∑ i ∈ S, deg u i : ℕ) : ℝ) := by
  have he : ∑ i ∈ S, deg u i = ∑ i ∈ Sᶜ, deg u i := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, u i j := by
        refine sum_congr rfl fun i hi => (sum_subset (subset_univ _) ?_).symm
        intro j _ hj
        exact ho.supp _ _ fun ha => hj (mem_compl.mpr ((hc i j ha).mp hi))
      _ = ∑ i ∈ Sᶜ, deg u i := by
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        rw [show (∑ j ∈ S, u j i) = (∑ j ∈ S, u i j) from
          sum_congr rfl fun j _ => ho.symm _ _]
        apply sum_subset (subset_univ _)
        exact fun j _ hj => ho.supp _ _ fun ha =>
          mem_compl.mp hi ((hc i j ha).mpr hj)
  rw [Gap.length,← sum_add_sum_compl S,← he,Nat.cast_add]
  ring

lemma color_misses {S : Finset V} (hc : Coloring G S) (ha : a ∉ S)
    (hn : b ∈ S ↔ Even (Fintype.card V / 2)) : Misses G a b := by
  intro u ho h
  rw [color_length ho hc] at h
  have he : 2 * (∑ i ∈ S, deg u i) + 4 = 3 * Fintype.card V := by exact_mod_cast h
  have hd : Fintype.card V = 2 * (Fintype.card V / 2) := by omega
  rw [Nat.even_iff] at hn
  by_cases hb : b ∈ S
  · have hz : Even (∑ i ∈ S.erase b, deg u i) := by
      refine even_sum _ fun i hi => ?_
      rw [← Nat.not_odd_iff_even,ho.odd]
      exact not_or.mpr ⟨ne_of_mem_of_not_mem (mem_erase.mp hi).2 ha,(mem_erase.mp hi).1⟩
    rw [← sum_erase_add _ _ hb] at he
    have hh := (ho.odd b).mpr (.inr rfl)
    rw [Nat.even_iff] at hz
    rw [Nat.odd_iff] at hh
    have ht := hn.mp hb
    omega
  have hz : Even (∑ i ∈ S, deg u i) := by
    refine even_sum _ fun i hi => ?_
    rw [← Nat.not_odd_iff_even,ho.odd]
    exact not_or.mpr ⟨ne_of_mem_of_not_mem hi ha,ne_of_mem_of_not_mem hi hb⟩
  have ht := mt hn.mpr hb
  rw [Nat.even_iff] at hz
  omega

end Poly.PairRun
