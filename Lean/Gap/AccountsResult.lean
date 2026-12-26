import Gap.AccountsBody
import Gap.AccountsCorners
import Gap.Obstruction

/-! # Charging the complete unpruned augmentation to the LP

Every member uses the same sample. A zero or single exit at an ordinary
cycle costs no surcharge. Plain members use at most one allowance and only
if they are leaves with two outward labels. Unused credit is pooled. -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

def standard : Prop := (∀ v ∈ fiber k, (H.inn k v).card = 2) ∧ 4 ≤ (fiber k).card

def chargeCount : ℕ :=
  if Contraction.Plain k then
    if ¬H.plan.tree.hasChild k ∧ (H.outs k).card = 2 then 1 else 0
  else if H.standard k then min (H.feeCount k) ((H.outs k).card - 1)
  else H.feeCount k

def allowanceCost (m : ℕ) : ℝ :=
  4 * ((fiber k).card : ℝ) + 2 * m - if k = H.plan.tree.root then 4 else 0

lemma ordinary_standard (hk : ¬Contraction.Plain k) (ho : C.Ordinary k) : H.standard k :=
  ⟨H.closed_two k hk ho.1,C.ordinary_size ho⟩

lemma cycle_cost (hs : H.standard k) : H.fits k (H.allowanceCost k ((H.outs k).card - 1)) := by
  have h := H.cycle_fit k hs.1 hs.2
  apply (show Can _ _ _ _ _ _ _ from h).mono
  unfold allowanceCost
  by_cases he : k = H.plan.tree.root
  · have hh : H.outs k = ∅ := (H.counts k).1.mpr he
    rw [hh,card_empty,ite_eq_left he,ite_eq_left he]
    norm_num; linarith
  have hp : 1 ≤ (H.outs k).card := card_pos.mpr (ne_empty_iff_nonempty.mp (mt (H.counts k).1.mp he))
  rw [ite_eq_right he,ite_eq_right he,Nat.cast_sub hp,Nat.cast_one]
  linarith

lemma plain_cost (hg : TwoConnected G) (hk : Contraction.Plain k) :
    H.fits k (H.allowanceCost k (H.chargeCount k)) := by
  let D := if ¬H.plan.tree.hasChild k ∧ (H.outs k).card = 2 then fiber k else ∅
  have one : fiber k = {H.plan.lower k} := by
    ext v
    exact ⟨fun hv => mem_singleton.mpr (hk _ _ (mem_fiber.mp hv) (H.plan.lo _)),
      fun hv => by rw [mem_singleton.mp hv]; exact mem_fiber.mpr (H.plan.lo _)⟩
  have only {v w} (hv : v ∈ fiber k) (hw : w ∈ fiber k) := hk _ _ (mem_fiber.mp hv) (mem_fiber.mp hw)
  have hd : D ⊆ fiber k := by unfold D; split <;> simp
  have hr : H.roots k ⊆ fiber k := by unfold roots; split <;> simp [one]
  have hb : ∀ e, a H.links e ∈ fiber k → b H.links e ∉ fiber k :=
    fun e hv hw => (Plan.host H.links C.packing_host e).ne (only hv hw)
  have hf : Flip (a H.links) (b H.links) (a H.links) (b H.links) (fiber k) := fun _ => .inl ⟨rfl,rfl⟩
  have ready : Ready (a H.links) (b H.links) (fiber k) (H.roots k) D := by
    intro v hv
    have he : exits (a H.links) v = H.outs k := by
      ext e
      simp only [exits,outs,outgoing,mem_filter,mem_univ,true_and]
      exact ⟨fun he => ⟨he.symm ▸ hv,hb e (he.symm ▸ hv)⟩,fun h' => only h'.1 hv⟩
    have h₁ : H.outs k = ∅ ↔ k = H.plan.tree.root := (H.counts k).1
    have h₂ : (H.outs k).card ≤ 2 := (H.counts k).2
    have hev := only hv (mem_fiber.mpr (H.plan.lo _))
    refine ⟨by rw [he,h₁]; by_cases hx : k = H.plan.tree.root <;> simp [roots,hev,hx],?_,?_⟩
    · rw [he]; omega
    intro hw
    rw [he] at hw
    have ht : (H.outs k).card = 2 := by omega
    have hn : k ≠ H.plan.tree.root := fun h => by rw [h₁.mpr h,card_empty] at ht; omega
    have hc : H.plan.tree.hasChild k := by
      by_contra hc
      rw [ite_eq_left (show v ∈ D by simpa [D,hc,ht] using hv)] at hw
      omega
    exact ⟨_,he ▸ ht,Subset.rfl,H.pair k hg hk hn hc v hv⟩
  have hf' := Accounts.ordered (Plan.host H.links C.packing_host) (H.descend k) hf ready hr hd
    (fun _ => 0) (fun e hv hw => (hb e hv hw).elim)
  have he : D.card = H.chargeCount k := by
    unfold D chargeCount
    rw [ite_eq_left hk]
    split <;> simp [one]
  rw [he] at hf'
  unfold fits allowanceCost
  convert hf' using 1
  unfold roots
  split <;> simp

theorem member_price (hg : TwoConnected G) :
    H.fits k (H.allowanceCost k (H.chargeCount k)) := by
  by_cases hk : Contraction.Plain k
  · exact H.plain_cost k hg hk
  unfold chargeCount
  rw [ite_eq_right hk]
  split
  · rename_i hs
    rcases min_choice (H.feeCount k) ((H.outs k).card - 1) with h|h
    · rw [h]; exact H.payment k hk
    · rw [h]; exact H.cycle_cost k hs
  exact H.payment k hk

theorem pooled (hg : TwoConnected G) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ k, H.chargeCount k : ℕ) := by
  obtain ⟨t,ht,h⟩ := H.all_fit _ (fun k => H.member_price k hg)
  simp only [allowanceCost,sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,
    Contraction.total,sum_ite_eq',mem_univ,ite_true] at h
  exact ⟨_,ht,by linarith⟩

end
end Gap.Cover.Augmentation
