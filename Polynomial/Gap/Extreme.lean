import Gap.Frontier

/-! # Support of an extreme capped optimum -/
noncomputable section
namespace Gap
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {x y : V → V → ℝ}

structure Essential (H : SimpleGraph V) (x : V → V → ℝ) : Prop where
  positive : ∀ i j, H.Adj i j → 0 < x i j
  mandatory : ∀ y, Feasible H y → Capped y → cost y ≤ cost x →
    ∀ i j, H.Adj i j → 0 < y i j
  extreme : ∀ u v, Feasible H u → Capped u → Feasible H v → Capped v →
    (∀ i j, u i j + v i j = 2 * x i j) → u = v

theorem Feasible.mono (hy : Feasible H y) (he : H ≤ G) : Feasible G y :=
  ⟨hy.symm,hy.nonneg,fun i j h => hy.supp i j (mt (fun h => he h) h),hy.cuts⟩

theorem essential_support (hg : Bridgeless G) (hx : Feasible G x) :
    ∃ (H : SimpleGraph V) (y : V → V → ℝ), H ≤ G ∧ Feasible H y ∧ Capped y ∧
      cost y = LP H ∧ cost y = LP G ∧ Essential H y := by
  obtain ⟨u,hu,hu'⟩ := LP_attained ⟨x,hx⟩
  obtain ⟨v,hv,hv',hcost⟩ := cap_feasible hg hu
  let S := {z | (Feasible G z ∧ cost z ≤ LP G) ∧ Capped z}
  have hcap : IsClosed {z : V → V → ℝ | Capped z} := by
    simp only [Capped,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (continuous_apply_apply i j) continuous_const
  have hS : IsCompact S := (feasible_sublevel_compact G (LP G)).inter_right hcap
  obtain ⟨y,⟨⟨hy,h₁⟩,h₂⟩,hmin,hext⟩ := fiber_extreme S hS
    ⟨v,⟨hv,hcost.trans hu'.le⟩,hv'⟩ (fun z h => h.1.1.nonneg)
  let H : SimpleGraph V :=
    { Adj := fun i j => 0 < y i j
      symm := ⟨fun i j h => by rwa [hy.symm]⟩
      loopless := ⟨fun i => by simp [hy.supp i i (by simp)]⟩ }
  have hsub : H ≤ G := by
    intro i j ha
    exact by_contra fun hn => (show 0 < y i j from ha).ne' (hy.supp i j hn)
  have hy' : Feasible H y :=
    ⟨hy.symm,hy.nonneg,fun i j ha => le_antisymm (le_of_not_gt ha) (hy.nonneg i j),hy.cuts⟩
  have hopt : cost y = LP G := le_antisymm h₁ hy.LP_le
  have hH : cost y = LP H := by
    obtain ⟨z,hz,hz'⟩ := LP_attained ⟨y,hy'⟩
    exact le_antisymm (h₁.trans ((hz.mono hsub).LP_le.trans hz'.le)) hy'.LP_le
  refine ⟨H,y,hsub,hy',h₂,hH,hopt,fun _ _ ha => ha,?_,?_⟩
  · intro z hz hc hz' i j ha
    have hz₀ (a b : V) (he : y a b = 0) := hz.supp a b
      (show ¬ H.Adj a b from fun h => (show 0 < y a b from h).ne' he)
    apply lt_of_le_of_ne (hz.nonneg i j)
    exact fun he => (show 0 < y i j from ha).ne'
      (hmin z ⟨⟨hz.mono hsub,hz'.trans h₁⟩,hc⟩ hz₀ i j he.symm)
  · intro a b ha hca hb hcb hm
    have he : cost a + cost b = 2 * cost y := by
      unfold cost deg
      rw [← add_div, ← mul_div_assoc]
      simp only [← sum_add_distrib,hm,mul_sum]
    exact hext a ⟨⟨ha.mono hsub,by linarith [hb.LP_le]⟩,hca⟩
      b ⟨⟨hb.mono hsub,by linarith [ha.LP_le]⟩,hcb⟩ hm

end Gap
