import Gap.AccountsOutside

/-! # All plain members, including the root and uncharged two-exit members -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Circle.Stem
def roots := if k = H.plan.tree.root then {H.plan.lower k} else (∅ : Finset V)

def fits (budget : ℝ) :=
  Can G (a H.links) (b H.links) (fiber k) (H.roots k) H.level budget

lemma all_fit (cost : C.Piece → ℝ) (h : ∀ k, H.fits k (cost k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ ∑ k, cost k := by
  apply H.round H.roots (H.plan.lower H.plan.tree.root) _ cost h
  intro k
  by_cases hk : k = H.plan.tree.root <;> simp [roots,hk]

lemma pair (hg : TwoConnected G) (h : Contraction.Plain k)
    (hn : k ≠ H.plan.tree.root) (hc : H.plan.tree.hasChild k)
    (v : V) (hv : v ∈ fiber k) :
    Safe (a H.links) (b H.links) v (fun e => decide (e ∈ exits (a H.links) v)) := by
  obtain ⟨w,hw,hw',ha⟩ := H.through k hg h hn hc
  have hw₀ : w ≠ H.plan.tree.root := by
    intro he
    rw [he,H.plan.tree.fixed] at hw'
    exact hn hw'.symm
  have hl := h _ _ (H.plan.lo k) (mem_fiber.mp hv)
  have hu := h _ _ ((H.plan.hi w).trans hw') (mem_fiber.mp hv)
  have hh : H.plan.lower w ≠ v := fun e =>
    hw ((H.plan.lo w).symm.trans ((congrArg C.owner e).trans (mem_fiber.mp hv)))
  have hp : H.plan.tree.parent k ≠ k := fun he =>
    (H.plan.tree.down k hn).ne (congrArg _ he)
  exact ⟨.inr (.inl ⟨k,hn⟩),.inr (.inl ⟨w,hw₀⟩),H.plan.upper k,H.plan.lower w,
    decide_eq_true (mem_filter.mpr ⟨mem_univ _,hl⟩),
    decide_eq_false (fun he => hh (mem_filter.mp he).2),.inl ⟨hl,rfl⟩,.inr ⟨hu,rfl⟩,
    ha.physical (mem_fiber.mp hv) (H.plan.hi k) (H.plan.lo w) hp hw⟩

lemma plain_fit (hg : TwoConnected G) (h : Contraction.Plain k) :
    H.fits k (C.credit H.plan.tree.root 4 k) := by
  let S := fiber k
  let D := if H.plan.tree.hasChild k then (∅ : Finset V) else S
  have one : S = {H.plan.lower k} := by
    ext v
    exact ⟨fun hv => mem_singleton.mpr (h _ _ (mem_fiber.mp hv) (H.plan.lo _)),
      fun hv => by rw [mem_singleton.mp hv]; exact mem_fiber.mpr (H.plan.lo _)⟩
  have only {v w} (hv : v ∈ S) (hw : w ∈ S) := h _ _ (mem_fiber.mp hv) (mem_fiber.mp hw)
  have hd : D ⊆ S := by unfold D; split <;> simp
  have hr : H.roots k ⊆ S := by unfold roots; split <;> simp [one]
  have hb : ∀ e, a H.links e ∈ S → b H.links e ∉ S :=
    fun e hv hw => (Plan.host H.links C.packing_host e).ne (only hv hw)
  have hf : Flip (a H.links) (b H.links) (a H.links) (b H.links) S := fun _ => .inl ⟨rfl,rfl⟩
  have ready : Ready (a H.links) (b H.links) S (H.roots k) D := by
    intro v hv
    have he : exits (a H.links) v = outgoing (a H.links) (b H.links) S := by
      ext e
      simp only [exits,outgoing,mem_filter,mem_univ,true_and]
      exact ⟨fun he => ⟨he.symm ▸ hv,hb e (he.symm ▸ hv)⟩,fun h' => only h'.1 hv⟩
    have hk := H.counts k
    have hbound : (outgoing (a H.links) (b H.links) S).card ≤ 2 := hk.2
    have hev := only hv (mem_fiber.mpr (H.plan.lo _))
    refine ⟨by rw [he,hk.1]; by_cases hx : k = H.plan.tree.root <;> simp [roots,hev,hx],?_,?_⟩
    · rw [he]
      omega
    intro hw
    have hn : k ≠ H.plan.tree.root := by
      intro hn
      rw [he,hk.1.mpr hn,card_empty] at hw
      omega
    have hc : H.plan.tree.hasChild k := by
      by_contra hc
      rw [ite_eq_left (show v ∈ D by simpa [D,hc])] at hw
      rw [he] at hw
      omega
    exact ⟨_,by rw [he] at hw ⊢; omega,Subset.rfl,H.pair k hg h hn hc v hv⟩
  have hf' := Accounts.ordered (Plan.host H.links C.packing_host) (H.descend k) hf ready hr hd
    (fun _ => 0) (fun e hv hw => (hb e hv hw).elim)
  apply hf'.mono
  have hc : (D.card : ℝ) ≤ C.allowance k := by
    by_cases ht : H.plan.tree.hasChild k
    · simp [D,ht]
    simpa [D,ht,one] using (show (1 : ℝ) ≤ C.allowance k by exact_mod_cast C.leaf_allowance H.plan h ht)
  unfold credit roots
  by_cases hk : k = H.plan.tree.root <;> simp [hk,S] at * <;> linarith

end
end Gap.Cover.Augmentation
