import Poly.WheelArc

namespace Poly.WheelTransport
open Gap Gap.Circle Gap.Ear Gap.Contraction Finset
open scoped Classical
variable {n : ℕ} {p a : Fin n}

def Const (f : Fin n → Prop) (p a : Fin n) :=
  ∀ i ∈ segment p a, ∀ j ∈ segment p a, f i ↔ f j

lemma transfer_side (h4 : 4 ≤ n) (h : p ≠ a) (u : Fin n ≃ Fin n) (f : Fin n → Prop)
    (hc : Const f p a) (hd : Const f a p)
    (hf : ∀ i, f i ↔ u i ∈ arc (u p) (u a))
    (hb : ¬ Close (u p) (u a)) :
    ∃ i ∈ segment p a, ∃ j ∈ segment a p, ¬ (f i ↔ f j) := by
  have hn := u.injective.ne h
  obtain ⟨x,hx,hxp⟩ := Ear.interior h4 hb
  obtain ⟨y,hy,hya⟩ := Ear.interior (p:=u a) (a:=u p) h4 (fun hh => hb (Or.symm hh))
  obtain ⟨i,rfl⟩ := u.surjective x
  obtain ⟨j,rfl⟩ := u.surjective y
  have hi := (hf i).mpr hx
  have hj := mt (hf j).mp ((arc_reverse hn _).mp hy)
  rcases sides h (mt (congrArg u) hxp) (mt (congrArg u) (notEnds hn (mem_erase.mpr ⟨hxp,hx⟩)).2) with hu|hu <;>
    rcases sides h (mt (congrArg u) (notEnds hn.symm (mem_erase.mpr ⟨hya,hy⟩)).2)
      (mt (congrArg u) hya) with hv|hv
  · exact (hj ((hc _ hu _ hv).mp hi)).elim
  · exact ⟨i,hu,j,hv,fun h' => hj (h'.mp hi)⟩
  · exact ⟨j,hv,i,hu,fun h' => hj (h'.mpr hi)⟩
  exact (hj ((hd _ hu _ hv).mp hi)).elim

lemma arc_long (h : p ≠ a) (u : Fin n ≃ Fin n) {f : Fin n → Prop}
    (hd : Const f a p) (hf : ∀ i, f i ↔ u i ∈ arc (u p) (u a))
    (hb : ¬ Close (u p) (u a)) {j} (hj : j ∈ segment a p) :
    n < 2 * (arc p a).card + 2 := by
  have hu := u.injective.ne h
  have hp : ∀ i ∈ (segment a p).image u, i ≠ u a ∧ i ≠ u p := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨u.injective.ne (notEnds h.symm hj).1,u.injective.ne (notEnds h.symm hj).2⟩
  have hcard : ((segment a p).image u).card = (segment a p).card := card_image_of_injective _ u.injective
  have hcomp : (arc a p) = (arc p a)ᶜ := ext fun i => (arc_reverse h i).trans mem_compl.symm
  have h' := seg_size h.symm
  rw [hcomp,card_compl,Fintype.card_fin] at h'
  have ub := card_le_univ (arc p a)
  rw [Fintype.card_fin] at ub
  by_cases he : f j
  · have sub : (segment a p).image u ⊆ segment (u p) (u a) := by
      intro i hi
      refine mem_erase.mpr ⟨(hp i hi).2,?_⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact (hf _).mp ((hd _ hx _ hj).mpr he)
    have hsub := card_le_card sub
    have := seg_size hu
    have hc : arc (u a) (u p) = (arc (u p) (u a))ᶜ :=
      ext fun i => (arc_reverse hu i).trans mem_compl.symm
    have hb' : n < 2 * (arc (u a) (u p)).card + 2 := lt_of_not_ge fun h' => hb (.inr h')
    rw [hc,card_compl,Fintype.card_fin] at hb'
    omega
  have sub : (segment a p).image u ⊆ segment (u a) (u p) := by
    intro i hi
    refine mem_erase.mpr ⟨(hp i hi).1,(arc_reverse hu i).mpr ?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact fun hh => he ((hd _ hx _ hj).mp ((hf _).mpr hh))
  have hsub := card_le_card sub
  have hsize := seg_size hu.symm
  have hc : arc (u a) (u p) = (arc (u p) (u a))ᶜ :=
      ext fun i => (arc_reverse hu i).trans mem_compl.symm
  rw [hc,card_compl,Fintype.card_fin] at hsize
  have hb' : n < 2 * (arc (u p) (u a)).card + 2 := lt_of_not_ge fun h' => hb (.inl h')
  omega

end Poly.WheelTransport
