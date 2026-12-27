import Gap.Rings

/-!
# Fractional two-factors without heavy triangles

Theorem 2.1 follows from the same optimal face with objective zero.
A graphic LP point of value n is included even without a cap assumption.
-/

namespace Gap

open Finset
noncomputable section

variable {V : Type} [Fintype V] {x z : V → V → ℝ}

/-- Equation (1), with zeroes outside the prescribed support. -/
structure FractionalTwoFactor (z : V → V → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ z i j
  symm : ∀ i j, z i j = z j i
  diagonal : ∀ i, z i i = 0
  capped : Capped z
  two : ∀ i, deg z i = 2
  triangle : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → z i j + z j k + z k i ≤ 2

/-- Theorem 2.1 on any prescribed feasible support. -/
theorem FractionalTwoFactor.exists_rings (hx : FractionalTwoFactor x) :
    ∃ z, FractionalTwoFactor z ∧ OddRings z ∧ ∀ i j, x i j = 0 → z i j = 0 := by
  have hh : PenaltyFeasible x x :=
    ⟨hx.nonneg,hx.symm,hx.capped,fun _ _ h => h,fun _ h => h,
      fun i j k a b c _ _ _ => hx.triangle i j k a b c⟩
  obtain ⟨z,hz⟩ := hh.exists_optimal
  have h0 (i : V) : z i i = 0 := hz.support i i (hx.diagonal i)
  have hb := hz.optimal x hh
  have hx0 : penalty x = 0 := by simp [penalty,hx.two]
  have hd (i : V) : deg z i = 2 := by
    have hle : |deg z i - 2| ≤ penalty z := single_le_sum
      (f := fun j => |deg z j - 2|) (fun j _ => abs_nonneg _) (mem_univ i)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hle.trans (hb.trans_eq hx0)) (abs_nonneg _)))
  have hl (i : V) : deg x i < 3 := by rw [hx.two]; norm_num
  exact ⟨z,⟨hz.nonneg,hz.symm,h0,hz.capped,hd,
    fun i j k ij ik jk => hz.tri i j k ij ik jk (hl i) (hl j) (hl k)⟩,
    (hz.halfOptimal h0).oddRings,hz.support⟩

/-- Equality in the singleton-cut sum forces the degree equations.
The pair and triple cuts supply the remaining constraints of (1). -/
theorem Feasible.two_factor [DecidableEq V] {G : SimpleGraph V} (hx : Feasible G x)
    (hn : 4 ≤ Fintype.card V) (he : cost x = (Fintype.card V : ℝ)) :
    FractionalTwoFactor x := by
  have hd (i : V) : deg x i = 2 := by
    have htot : (∑ _i : V, (2 : ℝ)) = ∑ j, deg x j := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      unfold cost at he
      linarith
    exact ((sum_eq_sum_iff_of_le (fun i _ => hx.two_le_deg (by omega) i)).mp htot i
      (mem_univ _)).symm
  have h0 (i : V) : x i i = 0 := hx.supp i i (by simp)
  refine ⟨hx.nonneg,hx.symm,h0,?_,hd,?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j; rw [h0]; norm_num
    let S : Finset V := {i,j}
    have hs : S ≠ univ := by
      have hc : S.card = 2 := by simp [S,hij]
      intro h
      rw [h,card_univ] at hc
      omega
    have hcut := hx.cuts S (by simp [S]) hs
    have hrow (a : V) : ∑ b ∈ Sᶜ, x a b = 2 - (x a i + x a j) := by
      have h := hd a
      rw [deg,← S.sum_add_sum_compl (x a)] at h
      simp [S,hij] at h ⊢
      linarith only [h]
    rw [cut] at hcut
    simp_rw [hrow] at hcut
    simp [S,hij,h0,hx.symm j i] at hcut
    linarith
  · intro i j k hij hik hjk
    linarith only [hx.triple hn hij hik hjk,hd i,hd j,hd k]

end
end Gap
