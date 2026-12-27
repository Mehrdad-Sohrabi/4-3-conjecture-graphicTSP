import Gap.SourceTwoPaths

/-!
# An alternative to the strict two-terminal estimate on the remaining graph

For a single source path, a cubic ordinary exit has a corner neighbor
outside that path. If this neighbor is cubic its component has at
least three attachments. With only three incidences at each terminal,
it receives both remaining incidences of the ordinary exit. Thus we
can delete the edge to this corner and apply the degree-two order.
-/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p c a x y : V} {C U Y : Finset V}
    {L : Exterior X V D} {d e : D} {eff : V → Prop}

namespace Slice

omit [Fintype V] [DecidableEq V] in
theorem separate (h : Slice G p a U) (h' : Slice G p a Y) (hx : x ∈ Y) (hx' : x ∉ U) :
    Disjoint U Y := by
  apply disjoint_left.mpr
  intro i hi hi'
  have he := h'.connected (fun u => u ∈ U) (fun u hu v hv hadj =>
    ⟨fun hu' => h.closed u hu' v (h'.inside v hv) hadj,
     fun hv' => h.closed v hv' u (h'.inside u hu) hadj.symm⟩) i hi' x hx
  exact hx' (he.mp hi)

theorem two_attachments (h : Slice G p a U) (h' : Slice G p a Y) (hd : Disjoint U Y)
    (hg : Components G p a C eff) (hu : U.Nonempty) (hy : Y.Nonempty)
    (ht : Shore.d G U = 2) (ht' : 3 ≤ Shore.d G Y) (ha : (neigh G a).card = 3) :
    2 ≤ (neigh G a ∩ Y).card := by
  have hb := Shore.nonseparable hg.base hg.cubic
  have huv := (h.bounds hg hu h' hy hd).1
  have hua := (h.rev.bounds hg.rev hu h'.rev hy hd).1
  rw [h.boundary hg.ne] at ht
  rw [h'.boundary hg.ne] at ht'
  by_contra! hh
  have full : ∀ i, G.Adj p i → i ∈ U ∪ Y := by
    have hlen := card_inter_add_card_sdiff (neigh G p) (U ∪ Y)
    have hdis : Disjoint (neigh G p ∩ U) (neigh G p ∩ Y) :=
      hd.mono inter_subset_right inter_subset_right
    rw [inter_union_distrib_left,card_union_of_disjoint hdis] at hlen
    have hdeg : (neigh G p).card ≤ 3 := hg.cubic p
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
    obtain ⟨j,hj⟩ := hZ.attached hb hg.ne ⟨_,hiz⟩
    obtain ⟨he,hjz⟩ := mem_inter.mp hj
    exact (mem_union.mp (full j (mem_neigh.mp he))).elim
      (disjoint_right.mp hz hjz) (disjoint_right.mp hz' hjz)
  have hdis : Disjoint (neigh G a ∩ U) (neigh G a ∩ Y) :=
    hd.mono inter_subset_right inter_subset_right
  rw [← eq,inter_union_distrib_left,card_union_of_disjoint hdis] at ha
  omega

theorem drop_direct (h : Slice G p a U) (h' : Slice G p a Y) (hd : Disjoint U Y)
    (hg : Components G p a C eff) (hu : U.Nonempty) (hy : Y.Nonempty)
    (ha : (neigh G a).card = 3) (he : G.Adj a p) :
    TwoConnected (breakAt G a p) := by
  let H := breakAt G a p
  have hb := Shore.nonseparable hg.base hg.cubic
  have hsub : H ≤ G := break_le _ _ _
  have hs {U : Finset V} (h : Slice G p a U) (hn : U.Nonempty) :
      Slice H p a U ∧ (neigh H p ∩ U).Nonempty ∧ (neigh H a ∩ U).Nonempty := by
    obtain ⟨i,hi⟩ := h.attached hb hg.ne hn
    obtain ⟨j,hj⟩ := h.rev.attached hb hg.ne.symm hn
    obtain ⟨hi,hiu⟩ := mem_inter.mp hi
    obtain ⟨hj,hju⟩ := mem_inter.mp hj
    refine ⟨h.keep hsub ?_,⟨i,mem_inter.mpr ⟨mem_neigh.mpr
      ⟨mem_neigh.mp hi,fun h => hg.ne h.1,fun e => (h.inside _ hiu).2 e.2⟩,hiu⟩⟩,
      ⟨j,mem_inter.mpr ⟨mem_neigh.mpr
        ⟨mem_neigh.mp hj,fun e => (h.inside _ hju).1 e.2,fun h => hg.ne h.1.symm⟩,hju⟩⟩⟩
    exact fun i hi j _ hij =>
      ⟨hij,fun e => (h.inside _ hi).2 e.1,fun e => (h.inside _ hi).1 e.1⟩
  obtain ⟨hU,h₁,h₂⟩ := hs h hu
  obtain ⟨hY,h₃,h₄⟩ := hs h' hy
  exact Shore.nonseparable (hU.restore hY hd h₁ h₂ h₃ h₄
    (after_cut hg.base hg.away he ha (fun h => (h.1 rfl).elim))) (Shore.down hg.cubic hsub)

theorem reduce_a (h : Slice G p a U) (hg : Components G p a C L.Effective)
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
  exact (two_sites hdel (Shore.down hg.cubic hs) he hc' ha' (h.inside _ hc).1 hca.symm
    hg.ne.symm ha hp).mono hs

end Slice
end Gap.Source
