import Gap.Integer
import Gap.LineCover
import Gap.RingLinesTour
import Gap.Assembly
import Gap.Patch

/-! # The remaining case of the four-thirds conjecture

The reductions in this file quantify only over feasible points and covers
whose numerical estimates are still insufficient. All assumptions on the
unproved cases are explicit arguments of the final implications.
-/
noncomputable section
open Finset
open scoped Classical
namespace Gap
open RingLines
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ}

def overhead (C : Cover G) (F : SimpleGraph V) : ℕ :=
  excess C F

theorem rounded_completion (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G)
    {C : Cover G} {F : SimpleGraph V} (hc : Completion C F) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) +
      2 * ((C.defect : ℝ) + overhead C F) := by
  exact hc.tour hn hg

/-- An unconditional additive error estimate on *every* two-connected
input. The excess is controlled by the number of rings and the number
of unpaid cycles left after choosing the matching. -/
theorem additive_bound (hn : 4 ≤ Fintype.card V) (hg : TwoConnected G)
    (hx : Feasible G x) :
    ∃ (C : Cover G) (F : SimpleGraph V) (t : V → V → ℕ), Completion C F ∧
      (C.defect : ℝ) ≤ 2 * (cost x - Fintype.card V) ∧ Tour G t ∧
      3 * length t ≤ 4 * (cost x - 1) + 2 * overhead C F := by
  obtain ⟨y,hy,hcap,hcost⟩ := cap_feasible (hg.bridgeless (by omega)) hx
  obtain ⟨C,hD⟩ := cover_lemma hn hy hcap
  obtain ⟨F,hF⟩ := complete C
  obtain ⟨t,ht,hc⟩ := rounded_completion (by omega) hg hF
  exact ⟨C,F,t,hF,by linarith,ht,by linarith⟩

def HardBlock (G : SimpleGraph V) (x : V → V → ℝ) : Prop :=
  ¬ SparseClass G ∧ ¬ IntegerOpt G ∧ ¬ TreeClass G ∧ ¬ Patch.Efficient G x ∧
  (∀ m, Feasible G (rel m) → 2 * cost x < length m + Fintype.card V - 1) ∧
  (∀ (C : Cover G) (F : SimpleGraph V), Completion C F →
    2 * (cost x - Fintype.card V) + 2 < (C.defect : ℝ) + overhead C F)

theorem easy_block (hn : 4 ≤ Fintype.card V) (hg : TwoConnected G)
    (hx : Feasible G x) (he : ¬ HardBlock G x) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x := by
  by_cases h : SparseClass G
  · obtain ⟨t,ht,hc⟩ := sparse_tour hn hx h
    exact ⟨t,ht,by linarith⟩
  by_cases ho : IntegerOpt G
  · obtain ⟨m,hm,heq⟩ := ho
    obtain ⟨t,ht,hc⟩ := Integer.bound hm hn
    exact ⟨t,ht,by linarith [hx.LP_le]⟩
  by_cases ht : TreeClass G
  · obtain ⟨t,htr,hc⟩ := tree_class (by omega) ht
    exact ⟨t,htr,by linarith [hx.LP_le]⟩
  by_cases hp : Patch.Efficient G x
  · exact Patch.easy (hg.connected (by omega)) hp
  by_cases hm : ∀ m, Feasible G (rel m) → 2 * cost x < length m + Fintype.card V - 1
  · have bad := mt (fun hs => show HardBlock G x from ⟨h,ho,ht,hp,hm,hs⟩) he
    push Not at bad
    obtain ⟨C,F,hF,hb⟩ := bad
    obtain ⟨t,htr,hc⟩ := rounded_completion (by omega) hg hF
    exact ⟨t,htr,by linarith⟩
  push Not at hm
  obtain ⟨m,hf,hc⟩ := hm
  obtain ⟨t,htr,hcost⟩ := Integer.sparsity hf (by omega)
  exact ⟨t,htr,by linarith⟩

/-- The precise residual statement. Only optimal, capped, fractional
points on two-connected hard blocks enter. The construction of a cover
and its completion is not part of this assumption. -/
def Residual : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (y : W → W → ℝ),
    4 ≤ Fintype.card W → TwoConnected H → Feasible H y → Capped y → cost y = LP H →
    HardBlock H y → ∀ (C : Cover H) (F : SimpleGraph W), Completion C F →
      (C.defect : ℝ) ≤ 2 * (cost y - Fintype.card W) → 3 ≤ overhead C F →
      ∃ t, Tour H t ∧ 3 * length t ≤ 4 * cost y

theorem block_of_residual (h : Residual) (hn : 4 ≤ Fintype.card V)
    (hg : TwoConnected G) (hx : Feasible G x) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x := by
  obtain ⟨z,hz,hopt⟩ := LP_attained ⟨x,hx⟩
  obtain ⟨y,hy,hcap,hcost⟩ := cap_feasible (hg.bridgeless (by omega)) hz
  have he : cost y = LP G := le_antisymm (hcost.trans hopt.le) hy.LP_le
  suffices ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost y by
    obtain ⟨t,ht,hc⟩ := this
    exact ⟨t,ht,by linarith [hx.LP_le]⟩
  by_cases hh : HardBlock G y
  · obtain ⟨C,hD⟩ := cover_lemma hn hy hcap
    obtain ⟨F,hF⟩ := complete C
    apply h G y hn hg hy hcap he hh C F hF hD
    have ht := hh.2.2.2.2.2 C F hF
    have ho : (2:ℝ) < overhead C F := by linarith
    exact_mod_cast ho
  exact easy_block hn hg hy hh

theorem ratio_of_residual (h : Residual) :
    integralityRatio (fun _ => True) = 4/3 := by
  apply ratio_of_uniform
  intro W _ _ H y hn hy
  have key {U : Type} [Fintype U] [DecidableEq U] {J : SimpleGraph U} {z : U → U → ℝ}
      (hu : 4 ≤ Fintype.card U) (hj : TwoConnected J) (hz : Feasible J z) (_ : True) :
      ∃ t, Tour J t ∧ 3 * length t ≤ 4 * cost z - 0 := by
    simpa using block_of_residual h hu hj hz
  obtain ⟨t,ht,hc,_⟩ := Blocks.orders_with_saving 0 le_rfl (by norm_num)
    (fun _ => True) (fun _ _ => trivial) key _ rfl (by omega) hy trivial
  exact ⟨t,ht,by linarith⟩

/-- Equivalence makes it explicit that the remaining hypothesis has not
been discharged and is sufficient even for the unrestricted supremum. -/
theorem ratio_iff_residual : integralityRatio (fun _ => True) = 4/3 ↔ Residual := by
  refine ⟨?_,ratio_of_residual⟩
  intro hr W _ _ H y hn _ hy _ _ _ _ _ _ _ _
  obtain ⟨t,ht,hc⟩ := ratio_isBound H y hn hy
  rw [hr] at hc
  exact ⟨t,ht,by linarith⟩

end Gap
