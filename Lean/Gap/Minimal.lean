import Gap.Extreme

/-!
# The exact obstruction on minimal supports

For the ratio it suffices to round one capped optimum on each essential
support. Splitting at a cut vertex after removing the zero edges strictly
decreases the number of vertices. This avoids assuming that an optimum
on a two-connected graph always has two-connected support.
-/
noncomputable section
namespace Gap
open Finset RingLines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ}

def EssentialRounding : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (y : W → W → ℝ),
    4 ≤ Fintype.card W → TwoConnected H → Feasible H y → Capped y → cost y = LP H →
    Essential H y → HardBlock H y → ∀ (C : Cover H) (F : SimpleGraph W), Completion C F →
      (C.defect : ℝ) ≤ 2 * (cost y - Fintype.card W) → 3 ≤ overhead C F →
      ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y

theorem essential_case (h : EssentialRounding) (hn : 4 ≤ Fintype.card V)
    (hg : TwoConnected G) (hx : Feasible G x) (hc : Capped x) (ho : cost x = LP G)
    (he : Essential G x) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x := by
  by_cases hh : HardBlock G x
  · obtain ⟨C,hD⟩ := cover_lemma hn hx hc
    obtain ⟨F,hF⟩ := complete C
    apply h G x hn hg hx hc ho he hh C F hF hD
    have ht := hh.2.2.2.2.2 C F hF
    have hl : (2:ℝ) < overhead C F := by linarith
    exact_mod_cast hl
  exact easy_block hn hg hx hh

theorem support_induction (N : ℕ)
    (caseBlock : ∀ {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {y : W → W → ℝ},
      Fintype.card W ≤ N → 4 ≤ Fintype.card W → TwoConnected H → Feasible H y → Capped y →
      cost y = LP H → Essential H y → ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y)
    (n : ℕ) (hnN : n ≤ N) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {y : W → W → ℝ},
      Fintype.card W = n → 2 ≤ n → Feasible H y → ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H y hw hn hy
    have split {J : SimpleGraph W} {z : W → W → ℝ}
        (hj : ¬ TwoConnected J) (hz : Feasible J z) :
        ∃ t, Tour J t ∧ 3 * length t ≤ 4 * cost z := by
      obtain ⟨t,ht,hb⟩ := Blocks.split_bound hj hz 0 (by
        intro A hA hl v hv
        simpa using ih _ (hl.trans_eq hw) (by omega) rfl hA hv)
      exact ⟨t,ht,by linarith⟩
    by_cases hg : TwoConnected H
    · by_cases h4 : 4 ≤ Fintype.card W
      · obtain ⟨J,z,hsub,hz,hc,ho,hp,he⟩ := essential_support (hg.bridgeless (by omega)) hy
        have hz' : ∃ t, Tour J t ∧ 3 * length t ≤ 4 * cost z := by
          by_cases hj : TwoConnected J
          · exact caseBlock (by omega) h4 hj hz hc ho he
          · exact split hj hz
        obtain ⟨t,ht,hb⟩ := hz'
        exact ⟨t,ht.mono hsub,by linarith [hy.LP_le]⟩
      have hd : Subcubic H := by
        intro i
        exact (card_le_univ _).trans (by omega)
      obtain ⟨t,ht,hb⟩ := subcubic_tour (by omega) hy hd
      exact ⟨t,ht,by linarith⟩
    exact split hg hy

theorem essential_all (h : EssentialRounding) (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {y : W → W → ℝ},
      Fintype.card W = n → 2 ≤ n → Feasible H y → ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y :=
  support_induction n (fun _ => essential_case h) n le_rfl

theorem ratio_iff_essential : integralityRatio (fun _ => True) = 4/3 ↔ EssentialRounding := by
  refine ⟨fun hr W _ _ H y hn _ hy _ _ _ hh C F hF hd he =>
    ratio_iff_residual.mp hr H y hn ‹TwoConnected H› hy ‹Capped y› ‹cost y = LP H› hh C F hF hd he,?_⟩
  intro h
  apply ratio_of_uniform
  intro W _ _ H y hn hy
  obtain ⟨t,ht,hb⟩ := essential_all h _ rfl (by omega) hy
  exact ⟨t,ht,by linarith⟩

end Gap
