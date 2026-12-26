import Gap.SourceSafe
import Gap.AdaptiveForks

/-! Attachment and deletion rules independent of the branching
restriction on two-edge shores. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G H : SimpleGraph V} {p c a x q : V} {C U Y Z S : Finset V}
    {L : Exterior X V D} {d e : D}

lemma minimize_rich (hb : ConnectedOn G univ 2) (hp : p ∉ S) (hs : Adaptive.Rich G S) :
    ∃ Z ⊆ S, MinimalShore G Z ∧ Adaptive.Rich G Z := by
  obtain ⟨Z,hz,hmin⟩ := exists_min_image (S.powerset.filter (Adaptive.Rich G)) card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs⟩⟩
  obtain ⟨hz,hr⟩ := mem_filter.mp hz
  have hZ := mem_powerset.mp hz
  refine ⟨Z,hZ,⟨hb,fun he => hp (hZ (by rw [he];simp)),hr.1,?_⟩,hr⟩
  intro T ht i hi hc
  have h₁ := hb T i (mem_univ _) hi p (mem_univ _) (fun h => hp (hZ (ht.1 h)))
  by_contra! h₂
  have h₃ : Adaptive.Rich G T := ⟨by omega,i,hi,hc⟩
  exact (card_lt_card ht).not_ge (hmin T
    (mem_filter.mpr ⟨mem_powerset.mpr (ht.1.trans hZ),h₃⟩))

namespace Slice
theorem bounds_hot (h : Slice G p a U) (hpa : p ≠ a) (hg : ConnectedOn G univ 2) (hsubc : Subcubic G)
    (hs : U.Nonempty) (hY : Slice G p a Y) (hn : Y.Nonempty) (hd : Disjoint U Y) :
    1 ≤ (neigh G p ∩ U).card ∧ (neigh G p ∩ U).card ≤ 2 ∧
      (2 ≤ (neigh G p ∩ U).card → (neigh G p \ U).card = 1 ∧ (neigh G p).card = 3) := by
  have hc := Shore.nonseparable hg hsubc
  have hp := card_pos.mpr (h.attached hc hpa hs)
  obtain ⟨i,hi⟩ := hY.attached hc hpa hn
  obtain ⟨he,hi⟩ := mem_inter.mp hi
  have hy := card_pos.mpr (show (neigh G p \ U).Nonempty from
    ⟨i,mem_sdiff.mpr ⟨he,disjoint_right.mp hd hi⟩⟩)
  have := card_inter_add_card_sdiff (neigh G p) U
  have hu : (neigh G p).card ≤ 3 := hsubc p
  omega

theorem two_attachments_hot (h : Slice G p a U) (h' : Slice G p a Y) (hd : Disjoint U Y)
    (hpa : p ≠ a) (hg : ConnectedOn G univ 2) (hsubc : Subcubic G) (hu : U.Nonempty) (hy : Y.Nonempty)
    (ht : Shore.d G U = 2) (ht' : 3 ≤ Shore.d G Y) (ha : (neigh G a).card = 3) :
    2 ≤ (neigh G a ∩ Y).card := by
  have hb := Shore.nonseparable hg hsubc
  have huv := (h.bounds_hot hpa hg hsubc hu h' hy hd).1
  have hua := (h.rev.bounds_hot hpa.symm hg hsubc hu h'.rev hy hd).1
  rw [h.boundary hpa] at ht
  rw [h'.boundary hpa] at ht'
  by_contra! hh
  have full : ∀ i, G.Adj p i → i ∈ U ∪ Y := by
    have hlen := card_inter_add_card_sdiff (neigh G p) (U ∪ Y)
    have hdis : Disjoint (neigh G p ∩ U) (neigh G p ∩ Y) :=
      hd.mono inter_subset_right inter_subset_right
    rw [inter_union_distrib_left,card_union_of_disjoint hdis] at hlen
    have hdeg : (neigh G p).card ≤ 3 := hsubc p
    intro i hi
    by_contra hn
    have := card_pos.mpr (show (neigh G p \ (U ∪ Y)).Nonempty from
      ⟨i,mem_sdiff.mpr ⟨mem_neigh.mpr hi,hn⟩⟩)
    omega
  have eq : neigh G a ∩ (U ∪ Y) = neigh G a := by
    apply inter_eq_left.mpr
    intro i hi
    have hei := mem_neigh.mp hi
    have hip : i ≠ p := by
      intro he
      subst i
      exact (mem_union.mp (full a hei.symm)).elim (fun h' => (h.inside _ h').2 rfl)
        (fun hy => (h'.inside _ hy).2 rfl)
    by_contra hn
    obtain ⟨Z,hZ,hiz⟩ := exists_of_inner G (show Inner p a i from ⟨hip,hei.ne.symm⟩)
    have hz := h.separate hZ hiz (fun h' => hn (mem_union_left _ h'))
    have hz' := h'.separate hZ hiz (fun h' => hn (mem_union_right _ h'))
    obtain ⟨j,hj⟩ := hZ.attached hb hpa ⟨_,hiz⟩
    obtain ⟨he,hjz⟩ := mem_inter.mp hj
    exact (mem_union.mp (full j (mem_neigh.mp he))).elim
      (disjoint_right.mp hz hjz) (disjoint_right.mp hz' hjz)
  have hdis : Disjoint (neigh G a ∩ U) (neigh G a ∩ Y) :=
    hd.mono inter_subset_right inter_subset_right
  rw [← eq,inter_union_distrib_left,card_union_of_disjoint hdis] at ha
  omega

theorem drop_hot (h : Slice G p a U) (h' : Slice G p a Y) (hd : Disjoint U Y)
    (hpa : p ≠ a) (hg : ConnectedOn G univ 2) (hsubc : Subcubic G) (hu : U.Nonempty) (hy : Y.Nonempty)
    (he : G.Adj a p) :
    TwoConnected (breakAt G a p) := by
  let H := breakAt G a p
  have hb := Shore.nonseparable hg hsubc
  have hsub : H ≤ G := break_le _ _ _
  have hs {U : Finset V} (h : Slice G p a U) (hn : U.Nonempty) :
      Slice H p a U ∧ (neigh H p ∩ U).Nonempty ∧ (neigh H a ∩ U).Nonempty := by
    obtain ⟨i,hi⟩ := h.attached hb hpa hn
    obtain ⟨j,hj⟩ := h.rev.attached hb hpa.symm hn
    obtain ⟨hi,hiu⟩ := mem_inter.mp hi
    obtain ⟨hj,hju⟩ := mem_inter.mp hj
    refine ⟨h.keep hsub ?_,⟨i,mem_inter.mpr ⟨mem_neigh.mpr
      ⟨mem_neigh.mp hi,fun h => hpa h.1,fun e => (h.inside _ hiu).2 e.2⟩,hiu⟩⟩,
      ⟨j,mem_inter.mpr ⟨mem_neigh.mpr
        ⟨mem_neigh.mp hj,fun e => (h.inside _ hju).1 e.2,fun h => hpa h.1.symm⟩,hju⟩⟩⟩
    exact fun i hi j _ hij =>
      ⟨hij,fun e => (h.inside _ hi).2 e.1,fun e => (h.inside _ hi).1 e.1⟩
  obtain ⟨hU,h₁,h₂⟩ := hs h hu
  obtain ⟨hY,h₃,h₄⟩ := hs h' hy
  apply Shore.nonseparable (hU.restore hY hd h₁ h₂ h₃ h₄ ?_) (Shore.down hsubc hsub)
  rintro T ⟨i,hi⟩ hp ha
  have ht := hg T i (mem_univ _) hi p (mem_univ _) hp
  rw [break_eq he T,ite_eq_left (by simp [ha,hp]),add_zero] at ht
  exact ht

theorem reduce_hot (h : Slice G p a U) (hpa : p ≠ a) (hsubc : Subcubic G)
    (hc : c ∈ U) (he : L.Effective c) (hc₂ : (neigh G c).card = 2)
    (ha : Exit L a d) (hp : Exit L p e) (h₃ : (neigh G a).card = 3)
    (hx : x ∉ U) (hadj : G.Adj a x) (hdel : TwoConnected (breakAt G a x)) :
    TwoLaw G L p a d e := by
  have hs := break_le G a x
  have hca := (h.inside _ hc).2
  have hcx : x ≠ c := ne_of_mem_of_not_mem hc hx |>.symm
  have hc' : (neigh (breakAt G a x) c).card = 2 := by
    rw [← Shore.singleton,Shore.away hadj hca hcx,Shore.singleton,hc₂]
  have ha' : (neigh (breakAt G a x) a).card = 2 := by
    rw [← Shore.singleton,ends hadj (by rwa [Shore.singleton])]
  exact (two_sites hdel (Shore.down hsubc hs) he hc' ha' (h.inside _ hc).1 hca.symm
    hpa.symm ha hp).mono hs

end Slice
end Gap.Source
