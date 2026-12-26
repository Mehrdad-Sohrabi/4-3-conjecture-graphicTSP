import Gap.AccountsOrder
import Gap.QuotientSpanning

/-! # Contraction data for the simultaneous local rules -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Slots (neigh mem_neigh)
def level (v : V) := H.rank (C.owner v)

lemma descend : Descends (a H.links) (b H.links) (fiber k) H.level := by
  intro e he hx
  cases e with
  | inl e =>
    exact (hx (mem_fiber.mpr ((internal.mp e.property.1).2.symm.trans (mem_fiber.mp he)))).elim
  | inr e => exact H.ordered e

lemma core_iff {e : Label H.links} (ha : a H.links e ∈ fiber k) (hb : b H.links e ∈ fiber k) :
    (core C.packing).Adj (a H.links e) (b H.links e) := by
  cases e with
  | inl e => exact e.property.1
  | inr e =>
    have he := H.ordered e
    unfold owner at he
    exact (he.ne (congrArg H.rank ((mem_fiber.mp hb).trans (mem_fiber.mp ha).symm))).elim

lemma inner_card (v : V) (hv : v ∈ fiber k) :
    (inner (a H.links) (b H.links) (fiber k) v).card = (neigh (core C.packing) v).card := by
  let f (e : Label H.links) := if a H.links e = v then b H.links e else a H.links e
  have endpoints (e) (he : e ∈ inner (a H.links) (b H.links) (fiber k) v) :
      (a H.links e = v ∧ b H.links e = f e) ∨ (a H.links e = f e ∧ b H.links e = v) := by
    have hi := (mem_filter.mp (mem_filter.mp he).1).2
    unfold f
    split <;> tauto
  apply card_bij (fun e _ => f e)
  · intro e he
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    have ho := H.core_iff k ha hb
    apply mem_neigh.mpr
    rcases endpoints e he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rwa [h₁,h₂] at ho
    · rw [h₁,h₂] at ho
      exact ho.symm
  · intro e he d hd heq
    apply unique_labels H.links H.tails H.rank H.down
    have h₁ := endpoints e he
    have h₂ := endpoints d hd
    grind
  · intro w hw
    have hw' := mem_neigh.mp hw
    have hm := mem_fiber.mpr ((internal.mp hw').2.symm.trans (mem_fiber.mp hv))
    obtain ⟨e,he⟩ := kept H.links hw'.1
    have hne := hw'.ne
    refine ⟨e,?_,?_⟩
    · simp only [Missing.inner,inc,mem_filter,mem_univ,true_and]
      grind
    · unfold f
      split <;> grind

lemma small (v : V) (hv : v ∈ fiber k) :
    (inner (a H.links) (b H.links) (fiber k) v).card ≤ 3 := by
  rw [H.inner_card k v hv]
  exact le_trans (card_le_card (fun _ h => mem_neigh.mpr (mem_neigh.mp h).1)) (C.subcubic v)

lemma three (hk : ¬Contraction.Plain k) : 3 ≤ (fiber k).card := by
  obtain ⟨v,hv⟩ := onto C.packing k
  have h := degree (M:=C.packing) (i:=v) (by rwa [hv])
  have hs : neigh (core C.packing) v ⊂ fiber k := by
    refine ⟨fun i hi => mem_fiber.mpr ((internal.mp (mem_neigh.mp hi)).2.symm.trans hv),?_⟩
    exact fun hh => (mem_neigh.mp (hh (mem_fiber.mpr hv))).ne rfl
  exact Nat.lt_of_le_of_lt h (card_lt_card hs)

lemma member (hk : ¬Contraction.Plain k) :
    Separation.Nonseparable (induced (a H.links) (b H.links) (fiber k)) := by
  let D := induced (a H.links) (b H.links) (fiber k)
  have h : Separation.graph D = inside k := by
    ext i j
    rw [inside_edge]
    constructor
    · rintro ⟨_,e,he⟩
      have hu := H.core_iff k e.property.1 e.property.2
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hu
      · exact hu.symm
    intro he
    refine ⟨fun hij => he.ne (congrArg Subtype.val hij),?_⟩
    obtain ⟨e,⟨ha,hb⟩|⟨ha,hb⟩⟩ := kept H.links he.1
    · exact ⟨⟨e,ha.symm ▸ i.property,hb.symm ▸ j.property⟩,.inl ⟨Subtype.ext ha,Subtype.ext hb⟩⟩
    · exact ⟨⟨e,ha.symm ▸ j.property,hb.symm ▸ i.property⟩,.inr ⟨Subtype.ext ha,Subtype.ext hb⟩⟩
  have h₂ : TwoConnected (Separation.graph D) := h.symm ▸ member_twoConnected C.subcubic k
  refine ⟨fun e he => (Plan.host H.links C.packing_host e.val).ne (congrArg Subtype.val he),
    h₂.connected ?_,h₂⟩
  rw [Fintype.card_coe]
  exact three k hk

lemma exits_eq :
    (outgoing (a H.links) (b H.links) (fiber k)).card =
      (univ.filter (fun e => src H.links e = k)).card := by
  symm
  apply card_bij (fun e _ => Sum.inr e)
  · intro e he
    have hx : part C.packing (start H.links e) = k :=
      (physical_arc H.links e).2.1.trans (mem_filter.mp he).2
    have hy : part C.packing (finish H.links e) ≠ k :=
      fun hy => (H.ordered e).ne (congrArg H.rank (hy.trans hx.symm))
    exact mem_filter.mpr ⟨mem_univ _,mem_fiber.mpr hx,mt mem_fiber.mp hy⟩
  · exact fun _ _ _ _ h => Sum.inr.inj h
  · rintro (e|e) he
    · have hh := (mem_filter.mp he).2
      exact (hh.2 (mem_fiber.mpr ((internal.mp e.property.1).2.symm.trans (mem_fiber.mp hh.1)))).elim
    · exact ⟨e,mem_filter.mpr ⟨mem_univ _,(physical_arc H.links e).2.1.symm.trans
        (mem_fiber.mp (mem_filter.mp he).2.1)⟩,rfl⟩

lemma counts :
    (outgoing (a H.links) (b H.links) (fiber k) = ∅ ↔ k = H.plan.tree.root) ∧
      (outgoing (a H.links) (b H.links) (fiber k)).card ≤ 2 := by
  rw [← card_eq_zero,H.exits_eq]
  by_cases hk : k = H.plan.tree.root
  · subst k
    simp [no_root]
  have h := outlets H.links hk
  exact ⟨iff_of_false (by omega) hk,h.2⟩

theorem round (root : C.Piece → Finset V) (v : V) (hr : ∀ k, root k ⊆ {v})
    (cost : C.Piece → ℝ)
    (h : ∀ k, Can G (a H.links) (b H.links) (fiber k) (root k) H.level (cost k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ ∑ k, cost k := by
  apply assemble (owner:=C.owner) (fun _ _ => mem_fiber) hr _ (fun e =>
    (Plan.host H.links C.packing_host e).ne) (expanded H.links) cost h
  exact fun _ _ hv _ hw => congrArg H.rank ((mem_fiber.mp hv).trans (mem_fiber.mp hw).symm)

end
end Gap.Cover.Augmentation
