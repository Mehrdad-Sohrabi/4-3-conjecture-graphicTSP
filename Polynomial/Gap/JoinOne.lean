import Gap.JoinRefund

/-! # A single designated corner is enough to pay for the second exit -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k r : C.Piece}

open Slots

lemma one_site (h : C.allowance k ≤ 1) (hn : ¬ C.Exceptional k) :
    ∃ t ∈ fiber k, ∀ i ∈ fiber k, i ≠ t → C.Corner i → Slots.kept C.m i ≠ ∅ := by
  by_cases he : (C.designatedCorners k).Nonempty
  · obtain ⟨t,ht⟩ := he
    have hh := (C.designated_allowance hn).trans h
    exact ⟨t,(mem_filter.mp ht).1,fun i hi het hc he =>
      het (card_le_one.mp hh _ (mem_filter.mpr ⟨hi,hc,he⟩) _ ht)⟩
  obtain ⟨v,hv⟩ := onto C.packing k
  exact ⟨v,mem_fiber.mpr hv,fun i hi _ hc hh =>
    he ⟨i,mem_filter.mpr ⟨hi,hc,hh⟩⟩⟩

lemma ForestActive.separate_off (h : X.ForestActive) (hl : X.LinkedExits k)
    (hs : X.Separate k) (ho : (X.outs k).card = 2)
    (i : V) (hi : i ∈ fiber k) (hc : C.Corner i) (hd : (X.insideAt k i).card = 2)
    (hm : Slots.kept C.m i ≠ ∅) : X.Active k i := by
  have hh : i ∈ C.fixedSites k := by
    rw [insideAt,X.inner_card k i hi] at hd
    exact mem_filter.mpr ⟨hi,hc,hd,hm⟩
  rcases h k i hh with h|h
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < ((X.outs k).erase e).card by
      rw [card_erase_of_mem he,ho];decide)
    have hd' := mem_erase.mp hd
    exact X.linked_active C.subcubic he hd'.2 (p:=⟨_,(mem_filter.mp he).2.1⟩)
      (q:=⟨_,(mem_filter.mp hd'.2).2.1⟩) rfl rfl
      (fun h => hd'.1 (hs hd'.2 he (congrArg Subtype.val h.symm))) (hl _ he _ hd'.2)
  exact h

theorem one_ring (h : X.ForestActive) (hr : C.RingMember k) (hn : ¬C.Exceptional k)
    (hl : X.LinkedExits k) (hd : X.Down k) (hs : X.Separate k) (ho : (X.outs k).card = 2)
    (hc : C.allowance k ≤ 1) : X.Accountable k ∅ (base k + 2) := by
  obtain ⟨t,ht,he⟩ := one_site hc hn
  have h₀ := X.reset_root k
  apply X.refund k ht hd (by omega) ho.le
  have hf : ∀ i ∈ fiber k, i ≠ t → C.Corner i → ((X.reset k).insideAt k i).card = 2 →
      (X.reset k).Active k i := by
    intro i hi hne hc hd
    rw [X.reset_inner] at hd
    exact X.reset_active _ i (h.separate_off hl hs ho _ hi hc hd (he _ hi hne hc))
  simpa using (X.reset k).single_offsite (R:={t}) hr hn ((X.reset k).closed_down k h₀)
    ht hf (by simp [h₀]) (by simp [h₀]) (by simp [h₀])

end Gap.Ear.Wiring

