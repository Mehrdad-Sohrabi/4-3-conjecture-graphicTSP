import Gap.AccountsAllocation

/-! # Two exits at a common site in a noncut member -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Circle.Stem
def Common : Prop :=
  (H.outs k).card = 2 ∧ ∀ e ∈ H.outs k, a H.links e = H.plan.lower k

lemma common_safe (hn : Noncut (graph C.packing G) k) (hc : H.plan.tree.hasChild k)
    (hp : H.Common k) :
    Safe (a H.links) (b H.links) (H.plan.lower k) (fun e => decide (e ∈ H.outs k)) := by
  let v := H.plan.lower k
  have hr : k ≠ H.plan.tree.root := by
    intro h
    have h' : H.outs k = ∅ := (H.counts k).1.mpr h
    have := hp.1
    rw [h',card_empty] at this
    omega
  obtain ⟨w,hw,hw',ha⟩ := H.through_noncut k hn hr hc
  have hw₀ : w ≠ H.plan.tree.root := by
    intro h
    rw [h,H.plan.tree.fixed] at hw'
    exact hr hw'.symm
  have hp₀ : H.plan.tree.parent k ≠ k :=
    fun he => (H.plan.tree.down k hr).ne (congrArg _ he)
  have hu : H.plan.upper k ∉ fiber k :=
    fun h => hp₀ ((H.plan.hi k).symm.trans (mem_fiber.mp h))
  have hv : v ∈ fiber k := mem_fiber.mpr (H.plan.lo k)
  let e : Plan.Label H.links := .inr (.inl ⟨k,hr⟩)
  have he : e ∈ H.outs k := mem_filter.mpr ⟨mem_univ _,hv,hu⟩
  have ho := ha.physical (H.plan.lo k) (H.plan.hi k) (H.plan.lo w) hp₀ hw
  have hwv : H.plan.lower w ∉ fiber k :=
    fun h => hw ((H.plan.lo w).symm.trans (mem_fiber.mp h))
  let d : Plan.Label H.links := .inr (.inl ⟨w,hw₀⟩)
  have hh : H.plan.upper w ∈ fiber k := mem_fiber.mpr ((H.plan.hi w).trans hw')
  by_cases heq : H.plan.upper w = v
  · have hne : d ∉ H.outs k := fun h => hwv (mem_filter.mp h).2.1
    exact ⟨e,d,H.plan.upper k,H.plan.lower w,decide_eq_true he,decide_eq_false hne,
      .inl ⟨rfl,rfl⟩,.inr ⟨heq,rfl⟩,ho⟩
  have hnp : ¬Contraction.Plain k := fun h => heq (h _ _ (mem_fiber.mp hh) (mem_fiber.mp hv))
  have hdeg := degree (M:=C.packing) (i:=v) (by rwa [mem_fiber.mp hv])
  rw [← H.inner_card k v hv] at hdeg
  obtain ⟨f,hf⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hdeg)
  obtain ⟨hi,hu',hv'⟩ := mem_filter.mp hf
  have hadj := Plan.host H.links C.packing_host f
  have touch : ∃ i ∈ fiber k, i ≠ v ∧ Touch (a H.links) (b H.links) v f i := by
    rcases (mem_filter.mp hi).2 with hu''|hv''
    · exact ⟨_,hv',hu'' ▸ hadj.ne.symm,.inl ⟨hu'',rfl⟩⟩
    · exact ⟨_,hu',hv'' ▸ hadj.ne,.inr ⟨hv'',rfl⟩⟩
  obtain ⟨i,hi,hi',ht⟩ := touch
  have hf' : Flip (a H.links) (b H.links) (a H.links) (b H.links) (fiber k) :=
    fun _ => .inl ⟨rfl,rfl⟩
  have h₁ := hf'.bypass (H.member k hnp) _ hv _ hh _ hi heq hi'
  have h₂ : H.plan.lower w ≠ v := ne_of_mem_of_not_mem hv hwv |>.symm
  have h₃ : f ∉ H.outs k := fun h => (mem_filter.mp h).2.2 hv'
  exact ⟨e,f,H.plan.upper k,i,decide_eq_true he,decide_eq_false h₃,.inl ⟨rfl,rfl⟩,ht,
    fun S hS => (ho S hS).trans ((hS d h₂ heq).trans (h₁ S hS))⟩

lemma common_cycle (hs : H.standard k) (hp : H.Common k)
    (h : Safe (a H.links) (b H.links) (H.plan.lower k) (fun e => decide (e ∈ H.outs k))) :
    H.fits k (H.allowanceCost k 0) := by
  have hr : k ≠ H.plan.tree.root := by
    intro h
    have hz : H.outs k = ∅ := (H.counts k).1.mpr h
    have hx := hp.1
    rw [hz,card_empty] at hx
    omega
  let P (v : V) := if v = H.plan.lower k then H.outs k else ∅
  have hl : Legal P (a H.links) (b H.links) := by
    intro v hv
    by_cases he : v = H.plan.lower k
    · subst v
      simp only [P,ite_true]
      exact ⟨hp.1,fun e he => mem_filter.mpr ⟨mem_univ _,.inl (hp.2 e he)⟩,h⟩
    simp [P,he] at hv
  have hc : (H.J k).card = (fiber k).card :=
    internal_count (fun e => (Plan.host H.links C.packing_host e).ne) hs.1
  refine ⟨P,hl,?_⟩
  intro I inst p B hw hh
  obtain ⟨U,hu,hprice⟩ := cycle_bits (J:=H.J k) (by rw [hc]; exact hs.2) p B hw.pos hw.prob (fun e he => hw.marginal e (mem_filter.mp he).2.1)
  let r : Plan.Label H.links → Bool := fun _ => false
  have hhit (i : I) (_ : k ≠ H.plan.tree.root) : ∃ e ∈ H.outs k, 0 < copies r (B i) e := by
    have hx := hh i _ (mem_fiber.mpr (H.plan.lo k))
    simp only [P,ite_true] at hx
    obtain ⟨e,he,he'⟩ := hx (card_pos.mp (by rw [hp.1]; decide))
    exact ⟨e,he,by simp [copies,he']⟩
  refine ⟨_,fun i => toggle_local (hu i) hs.1 (hhit i),?_⟩
  rw [cycle_price hw U r]
  have hcost : (∑ e ∈ H.outs k, price r e) = 4 := by norm_num [price,r,hp.1]
  rw [hcost,allowanceCost,ite_eq_right hr,Nat.cast_zero]
  rw [hc] at hprice
  unfold J at hprice
  linarith

end
end Gap.Cover.Augmentation
