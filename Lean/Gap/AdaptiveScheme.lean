import Gap.AdaptiveFibreCount

/-! # Constructing the full family of orientations and its adaptive law -/
noncomputable section
namespace Gap.Adaptive.Network
open Finset GraphicTSP GraphicTSP.Matching Labelled Peripheral Terminal
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {J : MGraph} {φ : E → J.Edge} {active : J.Edge → Prop} {z c : ℕ} {b : J.Edge}
    {S T : Finset ℕ} {v t : V} {i : ℕ} {N : Network G J active φ}

theorem adaptive (B : Ends N t z c) (h : Primitive J) (hs : SimpleStars J)
    (hc : ThreeConnected J) (hb : Joins b z c) :
    ∃ S T, ∃ (A : Zones J b z c S T) (P : Plan J z c S T) (K : Choices J z c S T),
      Saving (variations B A P K) := by
  obtain ⟨S,H,hcS⟩ := source h hs hc hb
  by_cases ht : ∃ T, Disjoint S T ∧ c ∈ T ∧ InducedRim J T
  · obtain ⟨U,hd,hu,hU⟩ := ht
    obtain ⟨T,sep,H'⟩ := sink h hs hc hb H hd hu hU
    let A : Zones J b z c S T := ⟨h,hs,hc,hb,H,Or.inl H',sep⟩
    obtain ⟨P⟩ := A.plan
    obtain ⟨K⟩ := A.choices
    refine ⟨S,T,A,P,K,saving_cycles (b := b) h hs ?_⟩
    exact ⟨S,T,sep,H.induced,H'.induced,InducedRim.cross hb A.src_mem A.t_out,
      InducedRim.cross (Or.symm hb) A.dst_mem A.s_out,A.cover_src K,A.cover_dst K H'.induced⟩
  · let A : Zones J b z c S {c} := ⟨h,hs,hc,hb,H,Or.inr rfl,by simpa using hcS⟩
    obtain ⟨P⟩ := A.plan
    obtain ⟨K⟩ := A.choices
    obtain ⟨u,hu,f,_,_,hf⟩ := H.induced.follow H.contains b
    let x : Meet S z := ⟨u,mem_erase.mpr ⟨(Obstruction.vertices h.wf hf).2.2.symm,hu⟩⟩
    let y : Fork {c} c := ⟨c,mem_singleton_self _,Or.inr rfl⟩
    exact ⟨S,{c},A,P,K,saving_source h x y
      ((H.induced.alternative (A.cover_src K) h hs hb H.contains hcS).resolve_right ht)⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma same_size {A : Finset E} {P : J.Edge → Prop}
    (h : Set.BijOn φ (↑A) {f | P f}) [DecidablePred P] :
    A.card = (univ.filter P).card := by
  apply card_bij (fun e _ => φ e)
  · exact fun _ he => mem_filter.mpr ⟨mem_univ _,h.1 he⟩
  · exact fun _ he _ hg hfg => h.2.1 he hg hfg
  · intro f hf
    obtain ⟨e,he,hf'⟩ := h.2.2 (mem_filter.mp hf).2
    exact ⟨e,he,hf'⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma completed {A : Finset E} (h : Primitive J) (hi : i ∈ J.verts)
    (ha : Set.BijOn φ (↑A) {f | J.Incident f i}) :
    Fibre J φ A ∧ A.card = 3 := by
  have heq := (same_size ha).trans (h.cubic i hi)
  exact ⟨Or.inr ⟨heq,i,hi,ha⟩,heq⟩

omit [Fintype V] in
lemma inner_lift {F : Type} (hv : N.base v = none) (l : E → F) (hl : Function.Injective l)
    {ψ : F → J.Edge} {U : Finset F} (eq : ∀ e, ψ (l e) = φ e)
    (incidence : U = (inc N.a N.d v).image l) :
    Fibre J ψ U := by
  obtain ⟨e,g,hn,_,_,he,hi⟩ := N.inner_pair (fun _ => 0) hv
  rw [incidence,hi,image_insert,image_singleton]
  refine Or.inl ⟨card_pair (hl.ne hn),?_⟩
  simp only [mem_insert,mem_singleton]
  grind

end Gap.Adaptive.Network
