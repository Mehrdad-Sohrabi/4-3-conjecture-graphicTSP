import Gap.AccountsCommon

/-! # Reserving a saturated common site in a nonsingleton member -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Circle.Stem

lemma common_order (hk : ¬Contraction.Plain k) (hp : H.Common k)
    (hh : Safe (a H.links) (b H.links) (H.plan.lower k) (fun e => decide (e ∈ H.outs k))) :
    H.fits k (H.allowanceCost k (if H.Anchored k then 0 else 1)) := by
  have hx : ∃ s ∈ fiber k, s ≠ H.plan.lower k ∧ H.port k s = ∅ ∧
      (H.Anchored k → H.Effective k s) := by
    by_cases ha : H.Anchored k
    · obtain ⟨s,hs,hne,hp,he⟩ := ha
      exact ⟨s,hs,hne,hp,fun _ => he⟩
    obtain ⟨s,hs,hne,hp⟩ := H.source k hk
    exact ⟨s,hs,hne,hp,fun h => (ha h).elim⟩
  obtain ⟨s,hs,hne,hs₀,he⟩ := hx
  have ht := mem_fiber.mpr (H.plan.lo k)
  have eq : H.port k (H.plan.lower k) = H.outs k :=
    Subset.antisymm (H.port_sub k ht)
      (fun e he => mem_filter.mpr ⟨mem_univ _,hp.2 e he,(mem_filter.mp he).2.2⟩)
  have hr : k ≠ H.plan.tree.root := by
    intro h
    have h' : H.outs k = ∅ := (H.counts k).1.mpr h
    have := hp.1
    rw [h',card_empty] at this
    omega
  let D := if H.Anchored k then ∅ else ({s} : Finset V)
  have hd : D ⊆ fiber k := by unfold D; split; exact empty_subset _; exact singleton_subset_iff.mpr hs
  have hw : s ∉ D → H.Effective k s := by
    intro hn
    apply he
    by_contra hx
    simp [D,hx] at hn
  have hx' (v) (hv : v ∈ fiber k) (hn : v ≠ H.plan.lower k) :
      (H.port k v).card ≤ 1 ∧ (v ∉ D → (H.inn k v).card + (H.port k v).card ≤ 3) := by
    have h₀ : H.port k v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun e he => hn ((mem_filter.mp he).2.1.symm.trans (hp.2 e (H.port_sub k hv he)))
    rw [h₀,card_empty,add_zero]
    exact ⟨by decide,fun _ => H.small k v hv⟩
  have hv := sites (Plan.host H.links C.packing_host) (H.descend k) (H.member k hk)
    hs ht hne hd (H.small k) hs₀ hw hx' ((eq ▸ hp.1 : (H.port k (H.plan.lower k)).card = 2).le)
    (fun _ => .inr (by change Safe _ _ _ (fun e => decide (e ∈ H.port k (H.plan.lower k)))
                       rwa [eq]))
  have hr₀ := mt (H.at_lower k).mp hr
  unfold port at hr₀
  rw [ite_eq_right hr₀] at hv
  unfold fits roots allowanceCost
  rw [ite_eq_right hr,ite_eq_right hr]
  convert hv using 1
  unfold D
  split <;> simp

lemma pair_charge (hk : ¬Contraction.Plain k)
    (hp : H.Common k) (hn : Noncut (graph C.packing G) k) (hc : H.plan.tree.hasChild k) :
    H.fits k (H.allowanceCost k (if H.standard k ∨ H.Anchored k then 0 else 1)) := by
  have hh := H.common_safe k hn hc hp
  by_cases hs : H.standard k
  · rw [ite_eq_left (Or.inl hs)]
    exact H.common_cycle k hs hp hh
  simp only [hs,false_or]
  exact H.common_order k hk hp hh

end
end Gap.Cover.Augmentation
