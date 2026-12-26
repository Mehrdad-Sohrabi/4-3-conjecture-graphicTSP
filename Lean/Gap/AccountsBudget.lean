import Gap.AccountsSites
import Gap.AccountsPlain

/-! # Uniform fallback charges with explicit sites for the extra terms -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Circle.Stem

abbrev outs := outgoing (a H.links) (b H.links) (fiber k)
abbrev port := ports (a H.links) (b H.links) (fiber k)
abbrev inn := Missing.inner (a H.links) (b H.links) (fiber k)

def ThinSites : Prop :=
  (H.port k (H.plan.lower k)).card ≤ 1 ∧
  ∀ v ∈ fiber k, v ≠ H.plan.lower k → (H.inn k v).card + (H.port k v).card ≤ 3

def Effective (v : V) : Prop :=
  (H.inn k v).card = 2 ∧ Safe (a H.links) (b H.links) v (fun e => decide (e ∈ H.inn k v))

lemma port_sub {v : V} (hv : v ∈ fiber k) : H.port k v ⊆ H.outs k := by
  intro e he
  obtain ⟨_,he,hb⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ _,he.symm ▸ hv,hb⟩

lemma at_lower : H.port k (H.plan.lower k) = ∅ ↔ k = H.plan.tree.root := by
  constructor
  · intro h
    by_contra hn
    let e : Plan.Label H.links := .inr (.inl ⟨k,hn⟩)
    have he : b H.links e ∉ fiber k := by
      intro he
      have eq := (H.plan.hi k).symm.trans (mem_fiber.mp he)
      exact (H.plan.tree.down k hn).ne (congrArg _ eq)
    exact (ne_empty_iff_nonempty.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,he⟩⟩) h
  · intro h
    exact subset_empty.mp ((H.counts k).1.mpr h ▸ H.port_sub k (mem_fiber.mpr (H.plan.lo k)))

lemma ordinary_ports (v : V) (hv : v ∈ fiber k) (hne : v ≠ H.plan.lower k) :
    (H.port k v).card ≤ 1 := by
  have hu := H.port_sub k hv
  by_cases hk : k = H.plan.tree.root
  · have he : H.outs k = ∅ := (H.counts k).1.mpr hk
    exact (card_le_card hu).trans (by rw [he]; simp)
  obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp (mt (H.at_lower k).mp hk)
  have he' := H.port_sub k (mem_fiber.mpr (H.plan.lo k)) he
  have hlt : H.port k v ⊂ H.outs k :=
    ⟨hu,fun hh => hne ((mem_filter.mp (hh he')).2.1.symm.trans (mem_filter.mp he).2.1)⟩
  exact Nat.le_of_lt_succ ((card_lt_card hlt).trans_le (H.counts k).2)

lemma source (hk : ¬ Contraction.Plain k) :
    ∃ s ∈ fiber k, s ≠ H.plan.lower k ∧ H.port k s = ∅ := by
  by_contra! hn
  have sub : (fiber k).erase (H.plan.lower k) ⊆ (H.outs k).image (a H.links) := by
    intro v hv
    obtain ⟨hnv,hv⟩ := mem_erase.mp hv
    obtain ⟨e,he⟩ := hn v hv hnv
    exact mem_image.mpr ⟨e,H.port_sub k hv he,(mem_filter.mp he).2.1⟩
  have hh := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_fiber.mpr (H.plan.lo _))] at hh
  have hs := three k hk
  by_cases hr : k = H.plan.tree.root
  · have he : H.outs k = ∅ := (H.counts k).1.mpr hr
    rw [he,card_empty] at hh
    omega
  obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp (mt (H.at_lower k).mp hr)
  have he' := H.port_sub k (mem_fiber.mpr (H.plan.lo k)) he
  have hlt : fiber k ⊆ (H.outs k).image (a H.links) := by
    intro v hv
    by_cases hv' : v = H.plan.lower k
    · exact mem_image.mpr ⟨e,he',(mem_filter.mp he).2.1.trans hv'.symm⟩
    exact sub (mem_erase.mpr ⟨hv',hv⟩)
  exact (by decide : ¬ (3:ℕ) ≤ 2)
    (hs.trans ((card_le_card hlt).trans (card_image_le.trans (H.counts k).2)))

lemma fee :
    ∃ D ⊆ fiber k, D.card ≤ (if H.ThinSites k then 0 else 1) ∧
      (∀ v ∈ fiber k, v ≠ H.plan.lower k → v ∉ D → (H.inn k v).card + (H.port k v).card ≤ 3) ∧
      ((H.port k (H.plan.lower k)).card = 2 → H.plan.lower k ∈ D) := by
  by_cases ht : H.ThinSites k
  · exact ⟨∅,empty_subset _,by simp,fun v hv hn _ => ht.2 v hv hn,
      fun h => by have := ht.1; omega⟩
  rw [ite_eq_right ht]
  have hr : k ≠ H.plan.tree.root := by
    intro hr
    have he (v) (hv : v ∈ fiber k) : H.port k v = ∅ := by
      have hx := H.port_sub k hv
      have hh : H.outs k = ∅ := (H.counts k).1.mpr hr
      rw [hh] at hx
      exact subset_empty.mp hx
    apply ht
    exact ⟨by simp [(H.at_lower k).mpr hr],fun v hv _ => by
      rw [he v hv,card_empty,add_zero]; exact H.small k v hv⟩
  obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp (mt (H.at_lower k).mp hr)
  have he' := H.port_sub k (mem_fiber.mpr (H.plan.lo k)) he
  let D := ((H.outs k).erase e).image (a H.links)
  have hD (v : V) (hv : v ∈ fiber k) (hm : v ∉ D) : H.port k v ⊆ {e} := by
    intro f hf
    by_contra hh
    apply hm
    exact mem_image.mpr ⟨f,mem_erase.mpr ⟨mt mem_singleton.mpr hh,H.port_sub k hv hf⟩,
      (mem_filter.mp hf).2.1⟩
  have hd : D ⊆ fiber k := by
    intro v hv
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (mem_erase.mp hf).2).2.1
  refine ⟨D,hd,card_image_le.trans ?_,?_,?_⟩
  · rw [card_erase_of_mem he']
    exact Nat.sub_le_sub_right (H.counts k).2 1
  · intro v hv hn hm
    have hh : H.port k v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      have hfe := mem_singleton.mp (hD v hv hm hf)
      subst f
      exact hn ((mem_filter.mp hf).2.1.symm.trans (mem_filter.mp he).2.1)
    rw [hh,card_empty,add_zero]
    exact H.small k v hv
  · intro h
    by_contra hm
    have hh := card_le_card (hD _ (mem_fiber.mpr (H.plan.lo k)) hm)
    rw [h,card_singleton] at hh
    omega

def Anchored : Prop :=
  ∃ s ∈ fiber k, s ≠ H.plan.lower k ∧ H.port k s = ∅ ∧ H.Effective k s

def feeCount : ℕ :=
  (if H.Anchored k then 0 else 1) + (if H.ThinSites k then 0 else 1)

lemma payment (hk : ¬ Contraction.Plain k) :
    H.fits k (4 * ((fiber k).card : ℝ) + 2 * H.feeCount k -
      (if k = H.plan.tree.root then 4 else 0)) := by
  have source' : ∃ s ∈ fiber k, s ≠ H.plan.lower k ∧ H.port k s = ∅ ∧
      (H.Anchored k → H.Effective k s) := by
    by_cases ha : H.Anchored k
    · obtain ⟨s,hs,hne,hp,he⟩ := ha
      exact ⟨s,hs,hne,hp,fun _ => he⟩
    obtain ⟨s,hs,hne,hp⟩ := H.source k hk
    exact ⟨s,hs,hne,hp,fun h => (ha h).elim⟩
  obtain ⟨s,hs,hne,hp,he⟩ := source'
  obtain ⟨D,hd,hd',h₁,h₂⟩ := H.fee k
  let F := if H.Anchored k then D else insert s D
  have sub : D ⊆ F := by unfold F; split <;> simp
  have hF : F ⊆ fiber k := by unfold F; split; exact hd; exact insert_subset hs hd
  have hcost : (F.card : ℝ) ≤ H.feeCount k := by
    suffices hh : F.card ≤ H.feeCount k by exact_mod_cast hh
    unfold F feeCount
    split
    · simpa
    have := card_insert_le s D
    omega
  have h₃ : s ∉ F → H.Effective k s := by
    intro h'
    apply he
    by_contra ha
    simp [F,ha] at h'
  have ht := mem_fiber.mpr (H.plan.lo k)
  have hl := (card_le_card (H.port_sub k ht)).trans (H.counts k).2
  have h₄ := sites (Plan.host H.links C.packing_host) (H.descend k) (H.member k hk)
    hs ht hne hF (H.small k) hp h₃ (fun v hv hn => ⟨H.ordinary_ports k v hv hn,
      fun hh => h₁ v hv hn (mt (@sub v) hh)⟩) hl (fun hh => .inl (sub (h₂ hh)))
  have hr : (if H.port k (H.plan.lower k) = ∅ then {H.plan.lower k} else (∅ : Finset V))
      = H.roots k := by simp [H.at_lower,roots]
  unfold port at hr
  rw [hr] at h₄
  apply h₄.mono
  unfold roots
  split <;> simp only [card_singleton,card_empty,Nat.cast_one,Nat.cast_zero] <;> linarith

/-- A deficit is charged only to unanchored sources and wide outgoing sites.
No plain member incurs a deficit. -/
def excess : ℕ := if Contraction.Plain k then 0 else H.feeCount k - C.allowance k

lemma charge (hg : TwoConnected G) :
    H.fits k (C.credit H.plan.tree.root 4 k + 2 * H.excess k) := by
  by_cases hk : Contraction.Plain k
  · simpa [excess,hk] using H.plain_fit k hg hk
  apply (show Can _ _ _ _ _ _ _ from H.payment k hk).mono
  have hm : (H.feeCount k : ℝ) ≤ C.allowance k + (H.excess k : ℝ) := by
    exact_mod_cast (show H.feeCount k ≤ C.allowance k + H.excess k by
      rw [excess,ite_eq_right hk]; omega)
  unfold credit
  linarith

theorem budget (hg : TwoConnected G) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * C.defect + 2 * ∑ k, (H.excess k : ℝ) := by
  obtain ⟨t,ht,hcost⟩ := H.all_fit _ (fun k => H.charge k hg)
  rw [sum_add_distrib,C.credit_total,← mul_sum] at hcost
  exact ⟨_,ht,by linarith⟩

end
end Gap.Cover.Augmentation
