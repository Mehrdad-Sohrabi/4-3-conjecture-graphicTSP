import Gap.AccountsSelect

/-! # Applying the two-edge rule starting with a cut of the original member -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Circle.Stem

lemma inactive (v : V) (h : ∀ e ∈ inc (a H.links) (b H.links) v, e ∈ H.inn k v) :
    ¬Active (a H.links) (b H.links) (fiber k) v := by
  rintro ⟨_,d,_,_,_,hd,_,hd',_⟩
  have hd₁ := h d (mem_filter.mpr ⟨mem_univ _,hd'.imp And.left And.left⟩)
  exact Bool.false_ne_true (hd.symm.trans (decide_eq_true hd₁))

def SmallContacts (T : Finset V) : Prop :=
  ∀ v ∈ T, (H.inn k v).card = 3 → ∀ e ∈ inc (a H.links) (b H.links) v, e ∈ H.inn k v

/-- The strict inequality is used only where a third active site could not
be found. The input T need not itself be minimal or internally connected. -/
theorem price_cut (hs : H.ThinSites k) {T : Finset V}
    (ht : T ⊆ fiber k) (hl : H.plan.lower k ∉ T)
    (hb : Branching (a H.links) (b H.links) (fiber k) T)
    (hc : (crosses (a H.links) (b H.links) (fiber k) T).card ≤ 2)
    (ho : ∀ e, a H.links e ∈ T → b H.links e ∈ fiber k)
    (ha : H.SmallContacts k T)
    (hpair : ∀ Z ⊆ T, Narrow (a H.links) (b H.links) (fiber k) Z →
      Separation.Nonseparable (induced (a H.links) (b H.links) Z) →
      ∀ x y : ↥Z, x ≠ y →
        (Missing.inner (a H.links) (b H.links) Z x.val).card = 2 →
        (Missing.inner (a H.links) (b H.links) Z y.val).card = 2 →
        (∀ v ∈ Z, v ≠ x.val → v ≠ y.val → Missing.inner (a H.links) (b H.links) Z v = H.inn k v) →
        (∀ v ∈ Z, v ≠ x.val → v ≠ y.val → ¬ Active (a H.links) (b H.links) (fiber k) v) →
        StrictPair G Z x y) :
    H.fitsGate k (H.allowanceCost k 0) := by
  have h₁ : T ⊂ fiber k := ⟨ht,fun h => hl (h (mem_fiber.mpr (H.plan.lo k)))⟩
  have hk : ¬Contraction.Plain k := by
    obtain ⟨v,hv,_⟩ := hb
    exact fun h => hl ((h v _ (mem_fiber.mp (ht hv)) (H.plan.lo k)) ▸ hv)
  have hst := sturdy_of_member (H.member k hk) (three k hk)
  obtain ⟨Z,hz,hm⟩ := select_narrow hst h₁ hb hc
  have hn := fun e => (Plan.host H.links C.packing_host e).ne
  have hi := hm.inside hst hn (H.small k)
  obtain ⟨x,y,e,d,he,hx,hy,hne,dx,dy,heq⟩ := hm.ends hst hn (H.small k)
  refine H.shore_rule k hs ⟨Z,x,y,e,d,hm.sub.1,hi,fun hh => hl (hz hh),he,
    fun f hf => ho f (hz hf),hx,hy,hne,dx,dy,?_,?_⟩
  · intro v hv hvx hvy hv'
    unfold Active at hv'
    simp_rw [heq _ hv hvx hvy] at hv' ⊢
    have hm₁ := hm.degree hst hn v hv
    rw [heq _ hv hvx hvy] at hm₁
    have hm₂ := H.small k v (ht (hz hv))
    have hm₃ : (H.inn k v).card ≠ 3 := fun h => H.inactive k v (ha v (hz hv) h) hv'
    unfold inn at hm₃
    omega
  · intro h
    apply hpair Z hz hm hi x y hne dx dy heq
    intro v hv hvx hvy
    have hh := h v hv hvx hvy
    unfold Active at hh
    simp_rw [heq _ hv hvx hvy] at hh
    exact hh

end
end Gap.Cover.Augmentation
