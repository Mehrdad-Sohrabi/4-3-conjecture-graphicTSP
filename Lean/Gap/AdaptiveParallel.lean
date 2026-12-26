import Gap.AdaptiveUntouched

/-! # The two disjoint parallel pairs obstruction from Section 9.2 -/
noncomputable section
namespace Gap.Adaptive.Policy
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {b e f : J.Edge} {i j : ℕ} {U : Finset ℕ}

def Parallel (J : MGraph) (i j : ℕ) (e f : J.Edge) :=
  e ≠ f ∧ Joins e i j ∧ Joins f i j

def Avoid (J : MGraph) (g : J.Edge) :=
  ∃ i j e f, Parallel J i j e f ∧ e ≠ g ∧ f ≠ g

def TwoPairs (J : MGraph) :=
  ∃ i j u v e f g d, Parallel J i j e f ∧ Parallel J u v g d ∧
    Disjoint ({i,j} : Finset ℕ) {u,v}

lemma joins_pair (h : J.WF) (hU : U = {i,j}) (he : e ∈ internalLabels J U) :
    Joins e i j := by
  obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
  rw [hU,mem_insert,mem_singleton] at hl hr
  have := h.fst_ne_snd e
  unfold Joins
  grind [Prod.ext_iff]

lemma pair_avoid (h : Valid b) (hs : J.verts.toFinset.card ≤ 2) (g : J.Edge) :
    Avoid J g := by
  let x := (J.ends g).1
  let y := (J.ends g).2
  have hm : ({x,y} : Finset ℕ) ⊆ J.verts.toFinset :=
    insert_subset (List.mem_toFinset.mpr (h.wf.fst_mem g))
      (singleton_subset_iff.mpr (List.mem_toFinset.mpr (h.wf.snd_mem g)))
  have hne : x ≠ y := h.wf.fst_ne_snd g
  have eq := eq_of_subset_of_card_le hm (by rw [card_pair hne];exact hs)
  have hj (e : J.Edge) : Joins e x y := joins_pair h.wf eq.symm
    (mem_filter.mpr ⟨mem_univ _,List.mem_toFinset.mpr (h.wf.fst_mem _),
      List.mem_toFinset.mpr (h.wf.snd_mem _)⟩)
  have cnt : ((star J x).erase g).card = 2 := by
    have hg : g ∈ star J x := mem_star.mpr (.inl rfl)
    rw [card_erase_of_mem hg,show (star J x).card = 3 from h.cubic _ (h.wf.fst_mem _)]
  obtain ⟨e,he,f,hf,hef⟩ := one_lt_card.mp (show 1 < ((star J x).erase g).card by omega)
  exact ⟨x,y,e,f,⟨hef,hj _,hj _⟩,(mem_erase.mp he).1,(mem_erase.mp hf).1⟩

namespace Side
variable (L : Side J)

lemma arc_pair (h : Valid b) (hs : L.U = {L.a,L.d}) :
    ∃ e ∈ L.internal, ∃ f ∈ L.internal, Parallel J L.a L.d e f := by
  have cnt : ((star J L.a).erase L.e).card = 2 := by
    have hg := mem_star.mpr ((incident_ends L.ax L.a).mpr (.inl rfl))
    rw [card_erase_of_mem hg,show (star J L.a).card = 3 from h.cubic _
      (List.mem_toFinset.mp (L.sub L.left))]
  have good (g : J.Edge) (hg : g ∈ (star J L.a).erase L.e) : g ∈ L.internal := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hg
    rcases L.local_cases h.wf L.left (mem_star.mp hm) with hh|hh|hh
    · exact hh
    · exact (hne hh.1).elim
    exact (L.distinct h hh.2).elim
  obtain ⟨e,he,f,hf,hef⟩ := one_lt_card.mp (show 1 < ((star J L.a).erase L.e).card by omega)
  exact ⟨e,good e he,f,good f hf,hef,joins_pair h.wf hs (good e he),joins_pair h.wf hs (good f hf)⟩

lemma extract (h : Avoid L.graph L.link) :
    ∃ i ∈ L.U, ∃ j ∈ L.U, ∃ e ∈ L.internal, ∃ f ∈ L.internal, Parallel J i j e f := by
  obtain ⟨i,j,g,d,⟨hne,hg,hd⟩,hg',hd'⟩ := h
  obtain ⟨e,rfl⟩ := (L.cases_label _).resolve_left hg'
  obtain ⟨f,rfl⟩ := (L.cases_label _).resolve_left hd'
  unfold Joins at hg hd
  rw [L.ends_keep] at hg hd
  obtain ⟨hi,hj⟩ := (inside (show Joins e.val i j from hg)).mp e.property
  exact ⟨i,hi,j,hj,e.val,e.property,f.val,f.property,
    fun he => hne (congrArg L.keep (Subtype.ext he)),hg,hd⟩

end Side

theorem avoid (h : Valid b) (hn : ¬ Feasible b True) : ∀ g : J.Edge, Avoid J g := by
  generalize hsize : J.verts.toFinset.card = n
  induction n using Nat.strong_induction_on generalizing J with
  | ind n ih =>
    by_cases hc : Cubic3 J
    · have hs : ¬3 ≤ J.verts.toFinset.card := fun hs => hn (cubic hc b (fun _ => hs))
      exact pair_avoid h (by omega)
    obtain ⟨U,m⟩ := choose h hc
    obtain ⟨L,rfl⟩ := side h.wf m.shore.1 m.shore.2.1
    let K := L.rev h.wf
    have hr := K.valid h (L.recover h m)
    intro g
    by_cases hg : g ∈ L.internal
    · obtain ⟨i,_,j,_,e,he,f,hf,hp⟩ := K.extract
        (ih _ (lt_of_lt_of_eq K.smaller hsize) hr (L.obstruction h m hn) rfl K.link)
      exact ⟨i,j,e,f,hp,fun hh => L.only hg (hh ▸ he),fun hh => L.only hg (hh ▸ hf)⟩
    obtain ⟨e,he,f,hf,hp⟩ := L.arc_pair h (L.shrink h m hn)
    exact ⟨_,_,e,f,hp,fun hh => hg (hh ▸ he),fun hh => hg (hh ▸ hf)⟩

theorem disjoint_pairs (h : Valid b) (hs : 3 ≤ J.verts.toFinset.card)
    (hn : ¬ Feasible b True) : TwoPairs J := by
  have hc : ¬ Cubic3 J := fun hc => hn (cubic hc b (fun _ => hs))
  obtain ⟨U,m⟩ := choose h hc
  obtain ⟨L,rfl⟩ := side h.wf m.shore.1 m.shore.2.1
  let K := L.rev h.wf
  have hr := K.valid h (L.recover h m)
  have hU := L.shrink h m hn
  obtain ⟨i,hi,j,hj,e,_,f,_,hp⟩ := K.extract (avoid hr (L.obstruction h m hn) K.link)
  obtain ⟨g,_,d,_,hq⟩ := L.arc_pair h hU
  refine ⟨_,_,_,_,_,_,_,_,hq,hp,?_⟩
  rw [← hU,disjoint_left]
  intro v hv hv'
  have hm : v ∈ L.W := by
    rcases mem_insert.mp hv' with rfl|hv'
    · exact hi
    exact (mem_singleton.mp hv').symm ▸ hj
  exact (mem_sdiff.mp (L.partition ▸ hm)).2 hv

end Gap.Adaptive.Policy
