import Gap.AccountsResult

/-! # A further unconditional reduction using physical joint realizations -/
namespace Gap
open Finset RingLines Bipolar
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ}

def OverBudget (G : SimpleGraph V) (x : V → V → ℝ) : Prop :=
  ∀ (C : Cover G) (H : C.Augmentation),
    2 * (cost x - Fintype.card V) + 2 < ((∑ k, H.chargeCount k : ℕ) : ℝ)

theorem pooled_rounding (hg : TwoConnected G) (h : ¬ OverBudget G x) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x := by
  unfold OverBudget at h
  push Not at h
  obtain ⟨C,H,hh⟩ := h
  obtain ⟨t,ht,hc⟩ := H.pooled hg
  exact ⟨t,ht,by linarith⟩

theorem OverBudget.three (h : OverBudget G x)
    (C : Cover G) (hd : (C.defect : ℝ) ≤ 2 * (cost x - Fintype.card V)) (H : C.Augmentation) :
    C.defect + 3 ≤ ∑ k, H.chargeCount k := by
  have hh := h C H
  have hle : (C.defect : ℝ) + 2 < ((∑ k, H.chargeCount k : ℕ) : ℝ) := by linarith
  exact_mod_cast hle

/-- All the quantified tests below are necessary for a counterexample
that survives the previous reductions. -/
def JointRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (y : W → W → ℝ),
    7 ≤ Fintype.card W → TwoConnected H → Feasible H y → Capped y → cost y = LP H →
    Essential H y → HardBlock H y → Tight.Many y → LargeSurplus H → OverBudget H y →
    ∀ (C : Cover H) (F : SimpleGraph W), Completion C F →
      (C.defect : ℝ) ≤ 2 * (cost y - Fintype.card W) → 3 ≤ overhead C F →
      (∀ P : C.Augmentation, C.defect + 3 ≤ ∑ k, P.chargeCount k) →
      ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y

theorem ratio_iff_joint : integralityRatio (fun _ => True) = 4/3 ↔ JointRemaining := by
  rw [ratio_iff_remaining]
  constructor
  · intro h W _ _ H y hn hg hy hc ho he hh hm hl _ C F hF hd hv _
    exact h H y hn hg hy hc ho he hh hm hl C F hF hd hv
  intro h W _ _ H y hn hg hy hc ho he hh hm hl C F hF hd hv
  by_cases ha : OverBudget H y
  · exact h H y hn hg hy hc ho he hh hm hl ha C F hF hd hv (ha.three C hd)
  exact pooled_rounding hg ha

end
end Gap
