import Gap.PivotRatio

/-! # A simultaneous residual for all current rounding constructions -/
namespace Gap
open Finset Ear Ear.Wiring RingLines Bipolar Contraction
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ}


def OverRates (G : SimpleGraph V) (x : V → V → ℝ) :=
  ∀ (C : Cover G) (P : Plan C.packing G) (X : Wiring C.packing G) (T : Finset C.Piece),
    C.Reached P X T → ∀ (v : V) (m : C.Piece → ℕ),
    (∀ k ∉ T.filter C.Ordinary, X.Rate k (if k = P.tree.root then {v} else ∅)
      (base k + 2 * m k - if k = P.tree.root then 4 else 0)) →
    2 * (cost x - Fintype.card V) + 2 < ((∑ k, m k : ℕ) : ℝ)

theorem pivot_success (h : ¬OverRates G x) : ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x := by
  unfold OverRates at h
  push Not at h
  obtain ⟨C,P,X,T,hr,v,m,h₁,h₂⟩ := h
  obtain ⟨t,ht,hc⟩ := X.combine_rates P.tree.root hr.classified.1
    (fun hm => hr.kept _ (.inl rfl) (mem_filter.mp hm).1) v m h₁
  exact ⟨_,ht,by linarith⟩

def PivotRemaining : Prop :=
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
      OverRates H y → (∀ D : Cover H, ¬D.PivotBound) →
      (∃ i j, C.Possible i ∧ C.Possible j ∧ i ≠ j) →
      ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y


theorem ratio_iff_pivot : integralityRatio (fun _ => True) = 4/3 ↔ PivotRemaining := by
  rw [ratio_iff_critical]
  constructor
  · intro h W _ _ H y hn hg hy hc ho he hh hm hl ha hs hp C F hF hd hv hw hx _ _ _
    exact h H y hn hg hy hc ho he hh hm hl ha hs hp C F hF hd hv hw hx
  intro h W _ _ H y hn hg hy hc ho he hh hm hl ha hs hp C F hF hd hv hw hx
  by_cases hr : OverRates H y
  · by_cases hd' : ∀ D : Cover H, ¬D.PivotBound
    · apply h H y hn hg hy hc ho he hh hm hl ha hs hp C F hF hd hv hw hx hr hd'
      by_contra! h₀
      exact hd' C (C.one_possible hg (by omega) (by rwa [← ho]) h₀)
    push Not at hd'
    obtain ⟨D,hD⟩ := hd'
    rw [ho]
    exact hD.tour hg (by omega)
  exact pivot_success hr

end
end Gap
