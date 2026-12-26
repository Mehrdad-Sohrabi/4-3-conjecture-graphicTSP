import Gap.AccountsTerminal
import Gap.AccountsCorners

/-! # Exterior routes between two distinct outgoing sites -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Circle.Stem
lemma monotone_rank {u w : C.Piece} (h : H.plan.tree.Below u w) : H.rank u ≤ H.rank w := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let v := H.plan.tree.parent^[n] w
    by_cases hv : v = H.plan.tree.root
    · change H.rank (H.plan.tree.parent v) ≤ _
      rw [hv,H.plan.tree.fixed,← hv]
      exact ih
    exact le_trans (H.down (.inl ⟨v,hv⟩)).le ih

variable {H k}
lemma earlier {e : Plan.Label H.links} (he : e ∈ H.outs k) :
    ¬H.plan.tree.Below k (C.owner (b H.links e)) := by
  obtain ⟨_,ha,hb⟩ := mem_filter.mp he
  have h := H.descend k e ha hb
  unfold level at h
  have hk : C.owner (a H.links e) = k := mem_fiber.mp ha
  rw [hk] at h
  exact fun hh => h.not_ge (H.monotone_rank hh)

lemma exits_outside {e d : Plan.Label H.links} (he : e ∈ H.outs k) (hd : d ∈ H.outs k) :
    Outside (a H.links) (b H.links) (a H.links e) (b H.links e) (b H.links d) := by
  have h₁ := earlier he
  have h₂ := earlier hd
  have hu : H.Apart k (C.owner (b H.links e)) (C.owner (b H.links d)) :=
    fun Q hQ => (H.up k _ h₁ Q hQ).trans (H.up k _ h₂ Q hQ).symm
  exact hu.physical (mem_fiber.mp (mem_filter.mp he).2.1) rfl rfl
    (fun h => h₁ ⟨0,h⟩) (fun h => h₂ ⟨0,h⟩)

lemma split_exit {e d : Plan.Label H.links} (he : e ∈ H.outs k) (hd : d ∈ H.outs k)
    (hne : a H.links e ≠ a H.links d) :
    Safe (a H.links) (b H.links) (a H.links e)
      (fun f => decide (f ∈ H.inn k (a H.links e))) := by
  obtain ⟨_,ha,hb⟩ := mem_filter.mp he
  obtain ⟨_,ha',hb'⟩ := mem_filter.mp hd
  have hn : ¬ Contraction.Plain k :=
    fun h => hne (h _ _ (mem_fiber.mp ha) (mem_fiber.mp ha'))
  have hh := degree (M:=C.packing) (i:=a H.links e) (by rwa [mem_fiber.mp ha])
  rw [← H.inner_card k _ ha] at hh
  obtain ⟨f,hf⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hh)
  obtain ⟨hi,hu,hv⟩ := mem_filter.mp hf
  have hadj := Plan.host H.links C.packing_host f
  have touch : ∃ i ∈ fiber k, i ≠ a H.links e ∧ Touch (a H.links) (b H.links) (a H.links e) f i := by
    rcases (mem_filter.mp hi).2 with hu'|hv'
    · exact ⟨_,hv,hu' ▸ hadj.ne.symm,.inl ⟨hu',rfl⟩⟩
    · exact ⟨_,hu,hv' ▸ hadj.ne,.inr ⟨hv',rfl⟩⟩
  obtain ⟨i,hi,hi',ht⟩ := touch
  have hf' : Flip (a H.links) (b H.links) (a H.links) (b H.links) (fiber k) :=
    fun _ => .inl ⟨rfl,rfl⟩
  have h₁ := hf'.bypass (H.member k hn) _ ha i hi _ ha' hi' hne.symm
  have h₂ := exits_outside he hd
  have h₃ : b H.links d ≠ a H.links e := fun h => hb' (h.symm ▸ ha)
  refine ⟨f,e,i,b H.links e,decide_eq_true hf,decide_eq_false (fun hm =>
    hb (mem_filter.mp hm).2.2),ht,.inl ⟨rfl,rfl⟩,?_⟩
  exact fun S hS => (h₁ S hS).trans ((hS d hne.symm h₃).trans (h₂ S hS).symm)

abbrev site {H : C.Augmentation} {k : C.Piece} {e : Plan.Label H.links}
    (he : e ∈ H.outs k) : ↥(fiber k) := ⟨_,(mem_filter.mp he).2.1⟩

def Isolated {e d : Plan.Label H.links} (he : e ∈ H.outs k) (hd : d ∈ H.outs k) :=
  ∀ v ∈ fiber k, v ≠ (site he).val → v ≠ (site hd).val →
    ¬ Safe (a H.links) (b H.links) v (fun f => decide (f ∈ H.inn k v))

set_option maxHeartbeats 650000 in
lemma terminal_cost {e d : Plan.Label H.links} (he : e ∈ H.outs k) (hd : d ∈ H.outs k)
    (hne : a H.links e ≠ a H.links d) (hn : Isolated he hd)
    {c o : Assembly.Piece ↥(fiber k)} (hc : Tour (inside k) c)
    (hop : OpenTour (inside k) (site he) (site hd) o) :
    GateCan G (a H.links) (b H.links) (fiber k) (H.roots k) H.level
      (length c + 2 * length o + 6) := by
  have hx : k ≠ H.plan.tree.root :=
    fun h => (ne_empty_iff_nonempty.mpr ⟨e,he⟩) ((H.counts k).1.mpr h)
  obtain ⟨r,hr,hcost⟩ := H.reserve k
  rw [roots,ite_eq_right hx]
  apply (Accounts.terminal (K:=inside k) (u:=site he) (w:=site hd) (c:=c) (o:=o) (r:=r) (Plan.host H.links C.packing_host) (H.descend k) (hr hx)
    (fun _ _ h => C.packing_host h) (fun h => hne (congrArg Subtype.val h))
    (split_exit he hd hne) hn hc hop).mono
  rw [hcost,ite_eq_right hx]
  have h₂ : ((H.outs k).card : ℝ) ≤ 2 := by exact_mod_cast (H.counts k).2
  linarith

end
end Gap.Cover.Augmentation
