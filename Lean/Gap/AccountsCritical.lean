import Gap.AccountsTarget

/-! # A simultaneous residual for the two different rounding constructions -/
namespace Gap
open Finset Ear Ear.Wiring RingLines Bipolar Contraction
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ}

def EarExcess (G : SimpleGraph V) (x : V → V → ℝ) :=
  ∀ (C : Cover G) (r : C.Piece) (X : Wiring C.packing G), X.PricedSystem r →
    2 * (cost x - Fintype.card V) + 2 < ((∑ k, X.bill k : ℕ) : ℝ)

theorem mixed_rounding (h : ¬EarExcess G x) : ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x := by
  unfold EarExcess at h
  push Not at h
  obtain ⟨C,r,X,hs,he⟩ := h
  obtain ⟨t,ht,hh⟩ := hs.tour X r
  exact ⟨_,ht,by linarith⟩

def Critical : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (y : W → W → ℝ),
    7 ≤ Fintype.card W → TwoConnected H → Feasible H y → Capped y → cost y = LP H →
    Essential H y → HardBlock H y → Tight.Many y → LargeSurplus H → OverBudget H y →
    EarExcess H y → ¬PeakClass H →
    ∀ (C : Cover H) (F : SimpleGraph W), Completion C F →
      (C.defect : ℝ) ≤ 2 * (cost y - Fintype.card W) → 3 ≤ overhead C F →
      (∀ P : C.Augmentation, C.defect + 3 ≤ ∑ k, P.chargeCount k) →
      (∀ r : C.Piece, ∃ S : Finset C.Piece,
        (∀ k ∈ S, Contraction.Plain k ∧ C.allowance k = 0) ∧
        (∀ i ∈ S, ∀ j ∈ S, ¬(Contraction.graph C.packing H).Adj i j) ∧
        3 ≤ S.card + ∑ k, ringCharge (C:=C) r k) →
      ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y

theorem ratio_iff_critical : integralityRatio (fun _ => True) = 4/3 ↔ Critical := by
  rw [ratio_iff_joint]
  constructor
  · intro h W _ _ H y hn hg hy hc ho he hh hm hl ha _ _ C F hF hd hv hw _
    exact h H y hn hg hy hc ho he hh hm hl ha C F hF hd hv (fun P => by convert hw P using 2; ext z; simp)
  intro h W _ _ H y hn hg hy hc ho he hh hm hl ha C F hF hd hv hw
  by_cases hs : EarExcess H y
  · by_cases hp : PeakClass H
    · rcases hp with (hsub|⟨_,D,hD,hb⟩)|⟨_,D,hD,hb|hb⟩
      · obtain ⟨t,ht,hc⟩ := subcubic_tour (by omega) hy hsub
        exact ⟨t,ht,by linarith⟩
      · obtain ⟨t,ht,hc⟩ := hb.tour (by omega) hg
        exact ⟨t,ht,by linarith⟩
      · obtain ⟨t,ht,hc⟩ := hb.tour D hg (by omega)
        exact ⟨t,ht,by linarith⟩
      obtain ⟨t,ht,hc⟩ := D.peaks hg (by omega) hb
      exact ⟨t,ht,by linarith⟩
    apply h H y hn hg hy hc ho he hh hm hl ha hs hp C F hF hd hv (fun P => by convert hw P using 2; ext z; simp)
    have hu : ¬C.PeakBound := fun hb => hp (.inr ⟨hg,C,by rwa [← ho],.inr hb⟩)
    unfold Cover.PeakBound at hu
    push Not at hu
    exact hu
  exact mixed_rounding hs

end
end Gap
