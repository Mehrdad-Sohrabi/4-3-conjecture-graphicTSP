import Gap.SourceManyLaw

/-!
# A source on each of two paths

Order both chosen components above the second exit. Its single
remaining incidence is paired with the ordinary outgoing edge.
-/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p c a x y : V} {C U Y : Finset V}
    {L : Exterior X V D} {d e : D}

namespace Slice

theorem two_order (h : Slice G p a U) (h' : Slice G p a Y) (hd : Disjoint U Y)
    (hpa : p ≠ a) (hg : TwoConnected G) (hc : c ∈ U) (hx : x ∈ Y)
    (h₂ : (neigh G c).card = 2) (h₂' : (neigh G x).card = 2)
    (ha : (neigh G a \ (U ∪ Y)).card = 1) :
    ∃ f : V → ℕ, Function.Injective f ∧
      (∀ i, i ≠ p → ∃ j, G.Adj i j ∧ f j < f i) ∧
      (∀ i, i ≠ c → i ≠ x → i ≠ p → ∃ j, G.Adj i j ∧ f i < f j) ∧
      ∀ i ∈ U ∪ Y, f a < f i := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (neigh G a \ (U ∪ Y)).card by omega)
  obtain ⟨hka,hko⟩ := mem_sdiff.mp hk
  have hak := mem_neigh.mp hka
  have hku : k ∉ U := fun h' => hko (mem_union_left _ h')
  have hky : k ∉ Y := fun h' => hko (mem_union_right _ h')
  obtain ⟨g,hg',gd,gu,ga,gb⟩ := h.initial hg hc h₂ ⟨k,mem_sdiff.mpr ⟨hka,hku⟩⟩
  obtain ⟨r,hr,rd,ru,ra,_⟩ := h'.initial hg hx h₂' ⟨k,mem_sdiff.mpr ⟨hka,hky⟩⟩
  obtain ⟨m,_,hm⟩ := exists_max_image univ g ⟨a,mem_univ _⟩
  let f := fun i => if i ∈ Y then g m + 1 + r i else g i
  have above (i j) (hi : i ∈ Y) (hj : j ∉ Y) : f j < f i := by
    simp only [f,ite_eq_left hi,ite_eq_right hj]
    have := hm j (mem_univ _)
    omega
  have hay : a ∉ Y := fun ha => (h'.inside _ ha).2 rfl
  have hau : a ∉ U := fun ha => (h.inside _ ha).2 rfl
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i j he
    by_cases hi : i ∈ Y <;> by_cases hj : j ∈ Y
    · simp only [f,ite_eq_left hi,ite_eq_left hj,add_right_inj] at he
      exact hr he
    · exact ((above _ _ hi hj).ne he.symm).elim
    · exact ((above _ _ hj hi).ne he).elim
    · simp only [f,ite_eq_right hi,ite_eq_right hj] at he
      exact hg' he
  · intro i hip
    by_cases hi : i ∈ Y
    · obtain ⟨j,hj,ht⟩ := rd _ hip
      refine ⟨j,hj,?_⟩
      by_cases hy : j ∈ Y
      · simpa [f,hi,hy]
      exact above _ _ hi hy
    by_cases hia : i = a
    · subst i
      exact ⟨k,hak,by simpa [f,hi,hky] using gb _ hku hak.ne.symm hpa⟩
    obtain ⟨j,hj,ht⟩ := gd _ hip
    have hn : j ∉ Y := fun h'j => hi (h'.closed _ h'j _ ⟨hip,hia⟩ hj.symm)
    exact ⟨j,hj,by simpa [f,hi,hn]⟩
  · intro i hic hix hip
    by_cases hi : i ∈ Y
    · obtain ⟨j,hj,ht⟩ := ru _ hix hip
      have hy : j ∈ Y := by by_contra hno; exact ht.not_ge (ra _ hi _ hno).le
      exact ⟨j,hj,by simpa [f,hi,hy]⟩
    obtain ⟨j,hj,ht⟩ := gu _ hic hip
    refine ⟨j,hj,?_⟩
    by_cases hj' : j ∈ Y
    · exact above _ _ hj' hi
    simpa [f,hi,hj']
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · simpa [f,disjoint_left.mp hd hi,hay] using ga _ hi _ hau
  exact above _ _ hi hay

theorem two_sources (h : Slice G p a U) (h' : Slice G p a Y) (hd : Disjoint U Y)
    (hpa : p ≠ a) (hg : TwoConnected G) (hsub : Subcubic G)
    (hc : c ∈ U) (hx : x ∈ Y) (he : L.Effective c) (he' : L.Effective x)
    (h₂ : (neigh G c).card = 2) (h₂' : (neigh G x).card = 2)
    (hr : (neigh G a \ (U ∪ Y)).card = 1)
    (ha : Exit L a d) (_hp : Exit L p e) : TwoLaw G L p a d e := by
  have hn : 3 ≤ Fintype.card V := by
    have h := card_lt_univ_of_notMem (s := neigh G c) (x := c) (by simp)
    omega
  obtain ⟨f,hf,hdown,hup,habove⟩ := h.two_order h' hd hpa hg hc hx h₂ h₂' hr
  obtain ⟨E,inst,A,B,adj,hb,lt,hle,down,hu,honly⟩ := label_order hg hn hf hdown
  have up (i) (hic : i ≠ c) (hix : i ≠ x) (hip : i ≠ p) : ∃ e, B e = i := by
    obtain ⟨j,hj,ht⟩ := hup i hic hix hip
    exact hu i j hj ht
  have hm : Many G L p a A B f := by
    refine ⟨hpa.symm,adj,hb,lt,fun i => (hle i).trans (hsub i),down,?_,
      up a (h.inside _ hc).2.symm (h'.inside _ hx).2.symm hpa.symm,
      honly _ hpa.symm _ hr habove⟩
    intro i hip
    by_cases hic : i = c
    · subst i; exact .inr ⟨(hle _).trans h₂.le,he⟩
    by_cases hix : i = x
    · subst i; exact .inr ⟨(hle _).trans h₂'.le,he'⟩
    exact .inl (up _ hic hix hip)
  exact hm.network ha e

theorem two_paths (h : Slice G p a U) (h' : Slice G p a Y) (hd : Disjoint U Y)
    (hg : Components G p a C L.Effective)
    (hc : c ∈ U) (hx : x ∈ Y) (he : L.Effective c) (he' : L.Effective x)
    (ht : Shore.d G U = 2) (ht' : Shore.d G Y = 2)
    (ha : Exit L a d) (hp : Exit L p e) : TwoLaw G L p a d e := by
  have hb := Shore.nonseparable hg.base hg.cubic
  have huv := (h.bounds hg ⟨c,hc⟩ h' ⟨x,hx⟩ hd).1
  have hyv := (h'.bounds hg ⟨x,hx⟩ h ⟨c,hc⟩ hd.symm).1
  have hua := (h.rev.bounds hg.rev ⟨c,hc⟩ h'.rev ⟨x,hx⟩ hd).1
  have hya := (h'.rev.bounds hg.rev ⟨x,hx⟩ h.rev ⟨c,hc⟩ hd.symm).1
  have h₂ := h.thin hg ht.le _ hc
  by_cases hda : (neigh G a).card = 2
  · exact two_sites hb hg.cubic he h₂ hda (h.inside _ hc).1 (h.inside _ hc).2.symm
      hg.ne.symm ha hp
  apply h.two_sources h' hd hg.ne hb hg.cubic hc hx he he' h₂ (h'.thin hg ht'.le _ hx) _ ha hp
  have hlen := card_inter_add_card_sdiff (neigh G a) (U ∪ Y)
  have hdis : Disjoint (neigh G a ∩ U) (neigh G a ∩ Y) :=
    hd.mono inter_subset_right inter_subset_right
  rw [inter_union_distrib_left,card_union_of_disjoint hdis] at hlen
  rw [h.boundary hg.ne] at ht
  rw [h'.boundary hg.ne] at ht'
  have hdeg : (neigh G a).card ≤ 3 := hg.cubic a
  omega

end Slice
end Gap.Source
