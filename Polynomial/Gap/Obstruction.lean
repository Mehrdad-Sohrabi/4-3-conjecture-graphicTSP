import Gap.TightSides

/-! # A narrower remaining case for the ratio

The extra requirements below are consequences of failure of explicit
rounding strategies. There is no LP optimality oracle or assumed
uncrossing lemma. The small-order result uses no enumeration.
-/
noncomputable section
namespace Gap
open Finset RingLines Bipolar
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ}

namespace Tight

def Irredundant (x : V → V → ℝ) (B : Finset (Finset V)) : Prop :=
  ∀ S ∈ B, ∃ d, Direction x d ∧ (∀ i, deg x i = 2 → deg d i = 0) ∧
    (∀ T ∈ B, T ≠ S → cut d T = 0) ∧ cut d S ≠ 0

theorem thin {L : Finset (Finset V)} (h : Determines x L) :
    ∃ B ⊆ L, Determines x B ∧ Irredundant x B := by
  obtain ⟨B,hB,hmin⟩ := exists_min_image (L.powerset.filter (Determines x)) Finset.card
    ⟨L,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨hs,hb⟩ := mem_filter.mp hB
  have hsub := mem_powerset.mp hs
  refine ⟨B,hsub,hb,?_⟩
  intro S hS
  have hf : ¬ Determines x (B.erase S) := by
    intro hh
    have he := hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset S B).trans hsub),hh⟩)
    exact (card_erase_lt_of_mem hS).not_ge he
  unfold Determines at hf
  push Not at hf
  obtain ⟨d,hd,hv,hw,hz⟩ := hf
  refine ⟨d,hd,hv,fun T ht hne => hw _ (mem_erase.mpr ⟨hne,ht⟩),?_⟩
  intro he
  apply hz
  apply hb d hd hv
  intro T ht
  by_cases ht' : T = S
  · rwa [ht']
  exact hw _ (mem_erase.mpr ⟨ht',ht⟩)

def Many (x : V → V → ℝ) : Prop :=
  ∀ r, ∃ L, Family x r L ∧ Determines x L ∧ Irredundant x L ∧
    cost x - Fintype.card V + 1 < (L.card : ℝ)

theorem few (hn : 4 ≤ Fintype.card V) (hg : TwoConnected G)
    (hx : Feasible G x) (hc : Capped x) (he : Essential G x) (hf : ¬ Many x) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x := by
  by_contra h
  apply hf
  intro r
  obtain ⟨L,hL,hl⟩ := basis hx hc he r
  obtain ⟨B,hs,hb,hi⟩ := thin hl
  refine ⟨B,⟨fun _ hu => hL.1 _ (hs hu),
    fun _ hu _ hv => hL.2 _ (hs hu) _ (hs hv)⟩,hb,hi,?_⟩
  exact lt_of_not_ge fun hle => h (paid hn hg hx hc he hb hle)

theorem six (hn : 2 ≤ Fintype.card V) (hs : Fintype.card V ≤ 6)
    (hx : Feasible G x) : ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x := by
  refine support_induction 6 ?_ _ hs rfl hn hx
  intro W _ _ H y hw h4 hg hy hc _ he
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card W by omega)
  obtain ⟨L,hL,hl⟩ := basis hy hc he r
  have hk : (L.card : ℝ) ≤ 1 := by exact_mod_cast small_family (by omega) hw hy hc hL
  exact paid h4 hg hy hc he hl (by linarith [hy.card_le (by omega)])

end Tight

def LargeSurplus (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, H ≤ G → TwoConnected H →
    4 * (LP G - Fintype.card V) + 2 < (surplus H : ℝ)

/-- Only these blocks still require a rounding argument. -/
def Remaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (y : W → W → ℝ),
    7 ≤ Fintype.card W → TwoConnected H → Feasible H y → Capped y → cost y = LP H →
    Essential H y → HardBlock H y → Tight.Many y → LargeSurplus H →
    ∀ (C : Cover H) (F : SimpleGraph W), Completion C F →
      (C.defect : ℝ) ≤ 2 * (cost y - Fintype.card W) → 3 ≤ overhead C F →
      ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y

theorem ratio_iff_remaining : integralityRatio (fun _ => True) = 4/3 ↔ Remaining := by
  rw [ratio_iff_essential]
  constructor
  · intro h W _ _ H y hn hg hy hc ho he hh _ _
    exact h H y (by omega) hg hy hc ho he hh
  intro h W _ _ H y hn hg hy hc ho he hh C F hF hd hv
  by_cases hn' : 7 ≤ Fintype.card W
  · by_cases hm : Tight.Many y
    · by_cases hl : LargeSurplus H
      · exact h H y hn' hg hy hc ho he hh hm hl C F hF hd hv
      unfold LargeSurplus at hl
      push Not at hl
      obtain ⟨J,hj,hJ,hb⟩ := hl
      obtain ⟨t,ht,hl⟩ := Bipolar.spanning hn hJ hj hb
      exact ⟨t,ht,by rwa [ho]⟩
    exact Tight.few hn hg hy hc he hm
  exact Tight.six (by omega) (by omega) hy

/-- A sharp class result that allows multiple vertices of high degree. -/
theorem surplus_ratio : integralityRatio (fun G => ¬ LargeSurplus G ∨ Subcubic G) = 4/3 := by
  apply integralityRatio_eq
  · intro W _ _ H y hn hy hh
    rcases hh with hh|hh
    · unfold LargeSurplus at hh
      push Not at hh
      obtain ⟨J,hj,hJ,hb⟩ := hh
      obtain ⟨t,ht,hl⟩ := Bipolar.spanning hn hJ hj hb
      exact ⟨t,ht,by linarith [hy.LP_le]⟩
    obtain ⟨t,ht,hl⟩ := subcubic_tour (by omega) hy hh
    exact ⟨t,ht,by linarith⟩
  · intro r hr
    exact Theta.subcubic_lower_bound fun G x hn hx hd => hr G x hn hx (.inr hd)

end Gap
