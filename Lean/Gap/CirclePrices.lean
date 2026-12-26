import Gap.CircleAttach

/-!
# Prices at the center of an ear (Section 7)

An odd cycle with at most three effective sites has slack 5/3.
Two such cycles together pay for a reserved central edge and the
two outer exits, including the outcome with neither exit selected.
-/

noncomputable section
namespace Gap.Circle

open Finset
variable {q : ℕ} {I : Type} [Fintype I] {p : I → ℝ}

def Savings (p : I → ℝ) (M : I → Fin q → ℕ) : Prop :=
  (∑ i, p i * length (physical (M i))) ≤ 4*(q:ℝ)/3 - 5/3

/-- With no effective sites use every cycle edge once. -/
theorem no_sites [NeZero q] (hq : 5 ≤ q) (hs : ∑ i, p i = 1) :
    Connected (q:=q) (fun _ => 1) ∧
    (∀ j, Even (deg (physical (q:=q) (fun _ => 1)) j)) ∧
    Savings (q:=q) p (fun _ _ => 1) := by
  refine ⟨connected_one _ (by simp),?_,?_⟩
  · intro j
    rw [degree (by omega)]
    decide
  · unfold Savings
    have h : (5:ℝ) ≤ q := by exact_mod_cast hq
    rw [← sum_mul, hs, physical,Labelled.matrix_length]
    simp
    linarith

theorem two_sites {a b : Fin q} (ho : Odd q) (hd : 2*(arc a b).card ≤ q)
    (hs : ∑ i, p i = 1) {u : I → Bool} (hu : Marginal p u (2/3)) :
    Savings p (fun i => gate a b (u i)) := by
  obtain ⟨n,hn⟩ := ho
  have hh : 2*((arc a b).card:ℝ)+1 ≤ q :=
    by exact_mod_cast (show 2*(arc a b).card + 1 ≤ q by omega)
  unfold Savings
  rw [gate_mean hs hu]
  linarith

theorem three_savings {a b c : Fin q} (hab : a < b) (hbc : b < c)
    (hs : ∑ i, p i = 1) {u v w : I → Bool}
    (hu : Marginal p u (2/3)) (hv : Marginal p v (2/3)) (hw : Marginal p w (2/3))
    (hsat : ∀ i, Saturated (u i) (v i) (w i)) :
    Savings p (fun i => ports a b c (u i) (v i)) := by
  unfold Savings
  rw [three_site_mean hab hbc hs hu hv hw hsat]
  linarith

/-- A single three-port center can pay for the two selected spokes. -/
theorem single_center {a b c : Fin q} (hab : a < b) (hbc : b < c)
    (hs : ∑ i, p i = 1) {u v w : I → Bool}
    (hu : Marginal p u (2/3)) (hv : Marginal p v (2/3)) (hw : Marginal p w (2/3))
    (hsat : ∀ i, Saturated (u i) (v i) (w i)) :
    (∑ i, p i * (length (physical (ports a b c (u i) (v i))) +
      ((u i).toNat + (v i).toNat + (w i).toNat : ℕ))) = 4*(q:ℝ)/3 := by
  have he (i : I) : (u i).toNat + (v i).toNat + (w i).toNat = 2 := hsat i
  simp only [he,mul_add,sum_add_distrib]
  rw [three_site_mean hab hbc hs hu hv hw hsat,← sum_mul,hs]
  norm_num

/-- Two centers pay for the reserved edge and a surviving outer exit.
This uses neither independence nor distinctness of the local sites. -/
theorem double_center {q' : ℕ} {M : I → Fin q → ℕ} {N : I → Fin q' → ℕ}
    (hm : Savings p M) (hn : Savings p N)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {u : I → Bool} (hu : Marginal p u (2/3)) (h r : I → Bool) :
    (∑ i, p i * (length (physical (M i)) + length (physical (N i)) +
      reserved (u i) + cash (h i) (r i))) ≤ 4*((q:ℝ)+q')/3 := by
  have he (i : I) : (reserved (u i) : ℝ) = 2 - (u i).toNat := by
    cases h' : u i <;> norm_num [reserved]
  have hc : (∑ i, p i * (cash (h i) (r i) : ℝ)) ≤ 2 := by
    calc
      _ ≤ ∑ i, p i * 2 := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast (exit_bits (h i) (r i)).2.2.2) (hp i)
      _ = _ := by rw [← sum_mul,hs,one_mul]
  unfold Savings at hm hn
  simp only [he,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [← sum_mul,hs,marginal_real hu]
  linarith

end Gap.Circle
