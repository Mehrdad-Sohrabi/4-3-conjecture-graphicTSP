import Gap.Construction
import Gap.Extension

/-! # Exact reduction of Theorem 0.1

The assumption in this file is a proposition, never an axiom.
The cover construction, passage to all blocks, floor, attainment, and
sharp lower bound are independent of the unresolved rounding result.
-/
noncomputable section
namespace Gap

/-- The remaining rounding claim of Theorem 13.1, with 3 times the price. -/
def CoverRounding : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    4 ≤ Fintype.card V → TwoConnected G → ∀ C : Cover G,
      ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * C.defect

/-- For the ratio alone the saving of four in the numerator is unnecessary. -/
def WeakRounding : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    4 ≤ Fintype.card V → TwoConnected G → ∀ C : Cover G,
      ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (Fintype.card V : ℝ) + 2 * C.defect

theorem block_of_rounding (hr : CoverRounding) : BlockBound := by
  intro V _ _ G x hn hg hx hc
  obtain ⟨C,hD⟩ := cover_lemma hn hx hc
  obtain ⟨t,ht,hc'⟩ := hr G hn hg C
  exact ⟨t,ht,by linarith⟩

theorem main_of_rounding (hr : CoverRounding) {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 4 ≤ Fintype.card V) (hg : G.Connected) :
    tsp G ≤ (⌊4 * (LP G - 1) / 3⌋ : ℤ) :=
  tsp_le_floor_of_tour_bound ((feasible_iff_connected (by omega)).mpr hg)
    (fun _ => of_blockBound (block_of_rounding hr) hn)

theorem uniform_of_rounding (hr : CoverRounding) : IsBound (4 / 3) := by
  intro V _ _ G x hn hx
  obtain ⟨t,ht,hc⟩ := of_blockBound (block_of_rounding hr) hn hx
  exact ⟨t,ht,by linarith⟩

theorem ratio_of_uniform (h : IsBound (4 / 3)) :
    integralityRatio (fun _ => True) = 4 / 3 := by
  apply integralityRatio_eq
  · exact fun G x hn hx _ => h G x hn hx
  · exact fun _ hr => Theta.lower_bound fun G x hn hx => hr G x hn hx trivial

theorem ratio_of_rounding (hr : CoverRounding) :
    integralityRatio (fun _ => True) = 4 / 3 :=
  ratio_of_uniform (uniform_of_rounding hr)


/-- For the supremum one can drop the root saving throughout the proof,
including in the block induction. -/
theorem ratio_of_weak_rounding (hr : WeakRounding) :
    integralityRatio (fun _ => True) = 4 / 3 := by
  have h {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ}
      (hn : 4 ≤ Fintype.card V) (hg : TwoConnected G) (hx : Feasible G x) (_ : True) :
      ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - 0 := by
    obtain ⟨y,hy,hcap,hcost⟩ := cap_feasible (hg.bridgeless (by omega)) hx
    obtain ⟨C,hD⟩ := cover_lemma hn hy hcap
    obtain ⟨t,ht,hc⟩ := hr G hn hg C
    exact ⟨t,ht,by linarith⟩
  apply ratio_of_uniform
  intro V _ _ G x hn hx
  obtain ⟨t,ht,hc,_⟩ := Blocks.orders_with_saving 0 le_rfl (by norm_num)
    (fun _ => True) (fun _ _ => trivial) h _ rfl (by omega) hx trivial
  exact ⟨t,ht,by linarith⟩

end Gap
