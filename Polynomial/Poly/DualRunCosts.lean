import Poly.DualRunOrder

/-! # Local charge when two terminal vertices have external exits -/
namespace Poly.Layout.Mandate.Two
open Gap Gap.Source Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {S : Finset (Fin n)} {E : Type} [Fintype E] [DecidableEq E]
    {a b A B : E → Fin n} {J : SimpleGraph ↥S} {p q c x y : ↥S}
    {f : Fin n → ℕ} {U P : Finset E} {i : Fin n}

theorem cap (hb : Best a b i U P) (hs : 2 ≤ U.card → Safe a b i (fun e => decide (e ∈ U)))
    (z : ℕ) (hc : U.card ≤ 2 + z) : units U P ≤ 2 + z := by
  by_cases hu : 2 ≤ U.card
  · obtain ⟨e,d,v,w,he,hd,ht,hl,ho⟩ := hs hu
    obtain ⟨u,h₁,h₂⟩ := exists_mem_notMem_of_card_lt_card
      (show ({e} : Finset E).card < U.card by rw [card_singleton]; omega)
    have hne : e ≠ u := fun h => h₂ (mem_singleton.mpr h.symm)
    have hsub : ({e,u} : Finset E) ⊆ U :=
      insert_subset (of_decide_eq_true he) (singleton_subset_iff.mpr h₁)
    have hp := hb.finds ⟨_,card_pair hne,hsub,e,d,v,w,by simp,decide_eq_false
      (fun h => (of_decide_eq_false hd) (hsub h)),ht,hl,ho⟩
    simpa [units,hp] using hc
  unfold units
  split <;> omega

theorem proper_safe (hl : ∀ e, a e ≠ b e) (hb : Bypass a b S)
    (hv : i ∈ S) (h₁ : ∃ e ∈ U, e ∈ Missing.inner a b S i)
    (h₂ : ∃ d ∈ Missing.inner a b S i, d ∉ U) :
    Safe a b i (fun e => decide (e ∈ U)) := by
  have touch (e) (he : e ∈ Missing.inner a b S i) :
      ∃ j ∈ S, j ≠ i ∧ Touch a b i e j := by
    obtain ⟨hd,ha,hb⟩ := mem_filter.mp he
    rcases (mem_filter.mp hd).2 with h|h
    · exact ⟨_,hb,h ▸ (hl e).symm,.inl ⟨h,rfl⟩⟩
    exact ⟨_,ha,h ▸ (hl e),.inr ⟨h,rfl⟩⟩
  obtain ⟨e,he,he'⟩ := h₁
  obtain ⟨d,hd,hd'⟩ := h₂
  obtain ⟨j,hj,hje,hjt⟩ := touch _ he'
  obtain ⟨u,hu,hue,hut⟩ := touch _ hd
  exact ⟨e,d,j,u,decide_eq_true he,decide_eq_false hd',hjt,hut,hb _ hv _ hj _ hu hje hue⟩

structure Direction (a b A B : E → Fin n) (S : Finset (Fin n)) (J : SimpleGraph ↥S)
    (f : Fin n → ℕ) : Prop where
  flip : Flip a b A B S
  lower : ∀ e, A e ∈ S → B e ∈ S → f (B e) < f (A e)
  adj : ∀ i j : ↥S, J.Adj i j ↔ ∃ e, Touch a b i.val e j.val
  near : ∀ i : ↥S, (Missing.inner a b S i.val).card = (neigh J i).card
  unique : ∀ (i j : ↥S) (e d : E), Touch a b i.val e j.val → Touch a b i.val d j.val → e = d
  bypass : Bypass a b S
  ne : ∀ e, a e ≠ b e

namespace Direction
variable (H : Direction a b A B S J f)
include H

theorem into (h : J.Adj x y) (he : f y.val < f x.val) :
    ∃ e ∈ exits A x.val, e ∈ Missing.inner a b S x.val ∧ B e = y.val := by
  obtain ⟨e,hi⟩ := (H.adj _ _).mp h
  have hh := H.flip e
  have hl := H.lower e
  have hx := x.property
  have hy := y.property
  unfold Touch at hi
  refine ⟨e,mem_filter.mpr ⟨mem_univ _,by grind⟩,?_,by grind⟩
  simp only [Missing.inner,Labelled.inc,mem_filter,mem_univ,true_and]
  grind

theorem prev (h : J.Adj x y) (he : f x.val < f y.val) :
    ∃ d ∈ Missing.inner a b S x.val, d ∉ exits A x.val := by
  obtain ⟨e,he,hh,he'⟩ := H.into h.symm he
  have ha := (mem_filter.mp he).2
  have hb := H.flip e
  have hx := x.property
  have hy := y.property
  have hn := Subtype.val_injective.ne h.ne
  refine ⟨e,?_,fun h => hn (((mem_filter.mp h).2).symm.trans ha)⟩
  simp only [Missing.inner,Labelled.inc,mem_filter,mem_univ,true_and]
  grind

theorem outside (x : ↥S) : ports a b S x.val ⊆ exits A x.val := by
  intro e he
  obtain ⟨_,ha,hb⟩ := mem_filter.mp he
  have := H.flip e
  exact mem_filter.mpr ⟨mem_univ _,by grind⟩

theorem inside (x : ↥S) (e) (he : e ∈ exits A x.val) (hn : e ∉ ports a b S x.val) :
    e ∈ Missing.inner a b S x.val ∧ ∃ y : ↥S, f y.val < f x.val ∧ Touch a b x.val e y.val := by
  have ha := (mem_filter.mp he).2
  have hh := H.flip e
  have hx := x.property
  simp only [ports,mem_filter,mem_univ,true_and] at hn
  have hb : B e ∈ S := by grind
  refine ⟨?_,⟨_,hb⟩,by rw [←ha]; exact H.lower e (ha.symm ▸ hx) hb,?_⟩
  · simp only [Missing.inner,Labelled.inc,mem_filter,mem_univ,true_and]
    grind
  unfold Touch
  grind

end Direction
end Poly.Layout.Mandate.Two
