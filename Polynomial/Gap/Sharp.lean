import Gap.Round
import Gap.Subcubic
import Gap.ThetaSub
import Gap.ThetaExact
import Gap.Ratio

/-! # The exact integrality ratio on subcubic graphs
This application of Section 5 is independent of all cover hypotheses.
It applies to every feasible graphic cut vector, including uncapped ones.
-/

noncomputable section
namespace Gap
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ}

theorem subcubic_tour (hn : 2 ≤ Fintype.card V) (hx : Feasible G x) (hd : Subcubic G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - 2 :=
  subcubic_of_block subcubic_block hn hx hd

theorem subcubic_uniform : IsSubcubicBound (4/3) := by
  intro W _ _ H y hn hy hd
  obtain ⟨t,ht,hc⟩ := subcubic_tour (by omega) hy hd
  exact ⟨t,ht,by linarith⟩

theorem subcubic_ratio : integralityRatio Subcubic = 4 / 3 :=
  integralityRatio_eq Subcubic subcubic_uniform (fun _ => Theta.subcubic_lower_bound)

theorem subcubic_floor (hn : 4 ≤ Fintype.card V) (hf : ∃ x, Feasible G x)
    (hd : Subcubic G) (hs : ¬ TwoConnected G ∨ (Fintype.card V : ℝ) + 1 / 2 ≤ LP G) :
    tsp G ≤ (⌊4 * (LP G - 1) / 3⌋ : ℤ) := by
  apply tsp_le_floor_of_tour_bound hf
  intro y hy
  rcases hs with h|h
  · obtain ⟨t,ht,hc⟩ := subcubic_of_block_cut subcubic_block (by omega) hy hd h
    exact ⟨t,ht,by linarith⟩
  · by_cases hG : TwoConnected G
    · obtain ⟨t,ht,hc⟩ := subcubic_block G hn hG hd
      exact ⟨t,ht,by linarith [hy.LP_le]⟩
    · obtain ⟨t,ht,hc⟩ := subcubic_of_block_cut subcubic_block (by omega) hy hd hG
      exact ⟨t,ht,by linarith⟩

end Gap
