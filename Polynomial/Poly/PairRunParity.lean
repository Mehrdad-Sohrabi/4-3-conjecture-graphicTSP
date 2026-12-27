import Poly.InsideBlocker
/-! # Recovering integer savings in the two-state cycle table -/
namespace Poly.PairRun
open Gap Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {a b : V} {t u : V → V → ℕ}

theorem open_integer (hab : a ≠ b) (ho : OpenTour G a b u) :
    ∃ m : ℕ, length u = (m : ℝ) := by
  have he : Even (∑ i, deg u i) := by
    rw [← sum_add_sum_compl ({a,b} : Finset V),sum_pair hab]
    apply Even.add
    · exact Odd.add_odd ((ho.odd _).mpr (.inl rfl)) ((ho.odd _).mpr (.inr rfl))
    apply even_sum
    intro i hi
    rw [← Nat.not_odd_iff_even,ho.odd]
    simpa using hi
  obtain ⟨n,hn⟩ := he
  exact ⟨n,by simp [length,hn]⟩

/-- No spanning open tour on the member hits the worst-case weak price exactly. -/
def Misses (G : SimpleGraph V) (a b : V) :=
  ∀ u, OpenTour G a b u → 2 * length u + 4 ≠ 3 * (Fintype.card V : ℝ)

theorem odd_misses (hab : a ≠ b) (hh : Odd (Fintype.card V)) : Misses G a b := by
  intro u ho he
  obtain ⟨m,hm⟩ := open_integer hab ho
  rw [hm] at he
  have h : 2*m + 4 = 3*Fintype.card V := by exact_mod_cast he
  obtain ⟨v,hv⟩ := hh
  omega

theorem rounded (hn : 2 ≤ Fintype.card V) (hab : a ≠ b)
    (ht : Tour G t) (ho : OpenTour G a b u)
    (h : length t + 2 * length u + 4 ≤ 4 * (Fintype.card V : ℝ))
    {credit : ℕ} (hc : credit = 4 ∨
       (credit = 5 ∧ Misses G a b) ∨ (credit = 6 ∧ Misses G a b ∧ Even (Fintype.card V))) :
    (Fintype.card V : ℝ) + 2 * length u + credit ≤ 4 * (Fintype.card V : ℝ) := by
  obtain ⟨m,hm⟩ := open_integer hab ho
  have hle := (card_le_LP hn ⟨_,ht.feasible⟩).trans ht.LP_le
  have h₁ : 2*m + 4 ≤ 3*Fintype.card V := by
    exact_mod_cast (show 2*(m:ℝ) + 4 ≤ 3*(Fintype.card V:ℝ) from by linarith)
  rw [hm]
  suffices h₂ : Fintype.card V + 2*m + credit ≤ 4 * Fintype.card V from by exact_mod_cast h₂
  rcases hc with rfl|⟨rfl,hc⟩|⟨rfl,hc,⟨j,hj⟩⟩
  · omega
  · have hx : 2*m + 4 ≠ 3 * Fintype.card V := by
      have hp := hc u ho
      rw [hm] at hp
      exact_mod_cast hp
    omega
  have hx : 2*m + 4 ≠ 3 * Fintype.card V := by
    have hp := hc u ho
    rw [hm] at hp
    exact_mod_cast hp
  omega

end Poly.PairRun
