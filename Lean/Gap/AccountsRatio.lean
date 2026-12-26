import Gap.AccountsClass

/-! # A sharp ratio for covers with sufficiently few unpaid members -/
namespace Gap
open Finset Contraction
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (C : Cover G)

/-- Only one member may be unrestricted. A second member may be an
unpaid cycle. All other members are plain or have the indicated credit. -/
theorem Cover.one_complex (r q : C.Piece) (hq : q = r ∨ C.circlePart q ∨ 1 ≤ C.allowance q)
    (h : ∀ k, k ≠ r → k ≠ q → Contraction.Plain k ∨
      (C.circlePart k ∧ 1 ≤ C.allowance k) ∨ 2 ≤ C.allowance k) : C.Budgeted := by
  have hh (k : C.Piece) : C.demand r k ≤ C.allowance k +
      (if k = r then 1 else 0) + (if k = q then 1 else 0) := by
    unfold demand
    by_cases hk : k = r
    · subst k
      simp only [ite_true]; split_ifs <;> omega
    by_cases ht : k = q
    · subst k
      rcases hq with hm|hm|hm <;> split_ifs <;> first | omega | tauto
    rcases h k hk ht with hm|⟨hm,h₁⟩|h₂ <;> split_ifs <;> omega
  refine ⟨r,(sum_le_sum (s:=univ) (fun k _ => hh k)).trans ?_⟩
  simp [sum_add_distrib,C.total_allowance,add_assoc]

/-- Covers are required only at an LP optimum, and can be chosen
independently of the vector once their defect is bounded. -/
def MemberClass (G : SimpleGraph V) : Prop :=
  Subcubic G ∨ TwoConnected G ∧
    ∃ C : Cover G, (C.defect : ℝ) ≤ 2 * (LP G - Fintype.card V) ∧ C.Budgeted

theorem member_ratio : integralityRatio MemberClass = 4/3 := by
  apply integralityRatio_eq
  · intro W _ _ H y hn hy hh
    rcases hh with hs|⟨hg,C,hd,hb⟩
    · obtain ⟨t,ht,hc⟩ := subcubic_tour (by omega) hy hs
      exact ⟨t,ht,by linarith⟩
    obtain ⟨t,ht,hc⟩ := hb.tour (by omega) hg
    exact ⟨t,ht,by linarith [hy.LP_le]⟩
  intro r hr
  exact Theta.subcubic_lower_bound fun H y hn hy hs => hr H y hn hy (.inl hs)

theorem OverBudget.not_budgeted {x : V → V → ℝ} (hn : 3 ≤ Fintype.card V)
    (hg : TwoConnected G) (ho : OverBudget G x)
    (hd : (C.defect : ℝ) ≤ 2 * (cost x - Fintype.card V)) : ¬C.Budgeted := by
  rintro ⟨r,hr⟩
  obtain ⟨H,he⟩ := C.augment hg hn r
  have h₁ := ho.three C hd H
  have h₂ := sum_le_sum (s:=univ) (fun k _ => H.charge_le k)
  rw [he] at h₂
  omega

end
end Gap
