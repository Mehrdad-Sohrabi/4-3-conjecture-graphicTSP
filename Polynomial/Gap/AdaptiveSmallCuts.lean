import Gap.AdaptiveParallel

/-! # Lifting both disjoint parallel pairs to the physical graph -/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP Obstruction Peripheral Flexible Policy Labelled Terminal Source Source.Chains Slots Shore
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G H : SimpleGraph V}
    {p x : V} {U : Finset ℕ} {J : MGraph} {i j : ℕ} {e f : J.Edge}

lemma Policy.Parallel.small (h : Regular J) (hg : Policy.Parallel J i j e f) :
    (boundary J {i,j}).card ≤ 2 := by
  obtain ⟨hi,hj,hij⟩ := vertices h.wf hg.2.1
  have sub : boundary J {i,j} ⊆ (star J i \ {e,f}) ∪ (star J j \ {e,f}) := by
    intro g h'
    have hm : g ∉ ({e,f} : Finset J.Edge) := by
      rw [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · rw [Policy.cross hg.2.1] at h'
        simp at h'
      rw [Policy.cross hg.2.2] at h'
      simp at h'
    obtain ⟨v,hv,_,_,he⟩ := Cubic3.witness h'
    have hi' := mem_star.mpr ((incident_ends he v).mpr (.inr rfl))
    rcases mem_insert.mp hv with rfl|hv
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi',hm⟩)
    obtain rfl := mem_singleton.mp hv
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi',hm⟩)
  have card (v) (hv : v ∈ J.verts) (hh : v = i ∨ v = j) :
      (star J v \ {e,f}).card = 1 := by
    have hs : ({e,f} : Finset J.Edge) ⊆ star J v :=
      insert_subset (mem_star.mpr ((incident_ends hg.2.1 v).mpr hh))
        (singleton_subset_iff.mpr (mem_star.mpr ((incident_ends hg.2.2 v).mpr hh)))
    rw [card_sdiff_of_subset hs,card_pair hg.1,show (star J v).card = 3 from h.cubic _ hv]
  have hl := (card_le_card sub).trans (card_union_le _ _)
  rw [card i hi (.inl rfl),card j hj (.inr rfl)] at hl
  exact hl

/-- The shore exposes two kernel vertices. Its physical cut has size two
and does not separate the original terminals. -/
def Small (G : SimpleGraph V) (p x : V) (S : Finset V) :=
  d G S = 2 ∧ (p ∈ S ↔ x ∈ S) ∧ (S.filter (Core G p x)).card = 2

def Twin (G : SimpleGraph V) (p x : V) :=
  ∃ S T, Small G p x S ∧ Small G p x T ∧ Disjoint S T

namespace Small
variable (P : Chains G (Core G p x) E)

lemma count (hu : U ⊆ P.closed.graph.verts.toFinset) :
    ((P.lift U.toList).filter (Core G p x)).card = U.card := by
  let idx (v : V) := Pack.key (P.anchor v)
  have eq (v) (hv : Core G p x v) : P.anchor v = ⟨v,hv⟩ := by simp [anchor,hv]
  apply card_bij (fun v _ => idx v)
  · intro v hv
    exact mem_toList.mp ((P.lifted _ v).mp (mem_filter.mp hv).1)
  · intro v hv w hw he
    have hh : P.anchor v = P.anchor w := Pack.inj he
    rw [eq v (mem_filter.mp hv).2,eq w (mem_filter.mp hw).2] at hh
    exact congrArg Subtype.val hh
  intro i hi
  obtain ⟨v,rfl⟩ := P.closed.onto i (List.mem_toFinset.mp (hu hi))
  exact ⟨v.val,mem_filter.mpr ⟨(P.lift_node _ v).mpr (mem_toList.mpr hi),v.property⟩,
    by unfold idx;rw [eq v.val v.property]⟩

lemma physical (h : Valid P.edge) (hu : U ⊆ P.closed.graph.verts.toFinset)
    (hn : U.card = 2) (he : ∃ v ∈ P.closed.graph.verts, v ∉ U)
    (hb : (boundary P.closed.graph U).card ≤ 2) (hc : ConnectedOn G univ 2) :
    Small G p x (P.lift U.toList) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < U.card by omega)
  have hs : Proper P.closed.graph U := ⟨hu,⟨v,hv⟩,he⟩
  have hm := h.away hs (le_antisymm hb (h.two hs))
  obtain ⟨w,hw,hw'⟩ := he
  obtain ⟨s,rfl⟩ := P.closed.onto v (List.mem_toFinset.mp (hu hv))
  obtain ⟨t,rfl⟩ := P.closed.onto w hw
  have hl : d G (P.lift U.toList) ≤ ((boundary P.closed.graph U).erase P.edge).card :=
    P.transfer _ _ U.toList
  rw [erase_eq_of_notMem hm] at hl
  have hm' := mt (P.dummy_cross _).mpr hm
  exact ⟨le_antisymm (hl.trans hb) (hc _ _ (mem_univ _) ((P.lift_node _ s).mpr
    (mem_toList.mpr hv)) _ (mem_univ _) (fun h' => hw' (mem_toList.mp ((P.lift_node _ t).mp h')))),
    by tauto,(count P hu).trans hn⟩

lemma necessary (h : Valid P.edge) (hc : ConnectedOn G univ 2)
    (ht : TwoPairs P.closed.graph) : Twin G p x := by
  obtain ⟨i,j,u,v,e,f,g,l,h₁,h₂,hd⟩ := ht
  have key (i j u : ℕ) (e f : P.closed.graph.Edge) (hh : Policy.Parallel _ i j e f)
      (hu : u ∈ P.closed.graph.verts) (hu' : u ∉ ({i,j} : Finset ℕ)) :
      Small G p x (P.lift ({i,j} : Finset ℕ).toList) := by
    obtain ⟨hi,hj,hne⟩ := vertices h.wf hh.2.1
    exact physical P h (insert_subset (List.mem_toFinset.mpr hi)
      (singleton_subset_iff.mpr (List.mem_toFinset.mpr hj))) (card_pair hne)
      ⟨u,hu,hu'⟩ (hh.small h.toRegular) hc
  have hn := key i j u e f h₁ (vertices h.wf h₂.2.1).1
    (fun he => disjoint_left.mp hd he (mem_insert_self _ _))
  have hm := key u v i g l h₂ (vertices h.wf h₁.2.1).1
    (fun he => disjoint_left.mp hd (mem_insert_self _ _) he)
  exact ⟨_,_,hn,hm,disjoint_left.mpr fun w hw hw' =>
    disjoint_left.mp hd (mem_toList.mp ((P.lifted _ w).mp hw))
      (mem_toList.mp ((P.lifted _ w).mp hw'))⟩

end Small

theorem no_twin (hc : ConnectedOn G univ 2) (hd : Subcubic G) (hne : p ≠ x)
    (h₁ : (neigh G p).card = 2) (h₂ : (neigh G x).card = 2)
    (h₃ : ∃ i, (neigh G i).card = 3) (hn : ¬Twin G p x) :
    ∃ a o, Tour G a ∧ OpenTour G p x o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨E,inst,⟨P⟩⟩ := build_chains (K:=Core G p x) hc hd hne h₁ (.inl rfl)
    (.inr (.inl rfl)) (fun _ he => Or.inr (Or.inr he))
  have hg := Protected.regular P hne h₁ h₂
  have hv := Protected.valid P hg hc
  have hs : 3 ≤ P.closed.graph.verts.toFinset.card := by
    obtain ⟨i,hi⟩ := h₃
    have hip : i ≠ p := by rintro rfl; omega
    have hix : i ≠ x := by rintro rfl; omega
    let u := (⟨i,.inr (.inr hi)⟩ : Node (Core G p x))
    let T := ({u,start G p x,stop G p x} : Finset (Node (Core G p x)))
    have hh : T.card = 3 := by
      have hp : u ≠ start G p x := fun e => hip (congrArg Subtype.val e)
      have hx : u ≠ stop G p x := fun e => hix (congrArg Subtype.val e)
      have hpx : start G p x ≠ stop G p x := fun e => hne (congrArg Subtype.val e)
      simp [T,hp,hx,hpx]
    rw [← hh]
    exact card_le_card_of_injOn Pack.key (fun v _ =>
      List.mem_toFinset.mpr (P.closed.mem v)) Pack.inj.injOn
  apply (P.network (start G p x) (stop G p x)).of_policy hg
    (.inl (P.closing _ _)) (index_node (start G p x)) (index_node (stop G p x))
  by_contra hh
  exact hn (Small.necessary P hv hc (Policy.disjoint_pairs hv hs hh))

end Gap.Adaptive
