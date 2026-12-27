import Gap.AdaptiveHotPath

/-! After preparing a source inside a single two-edge shore,
all the outside hypotheses still apply beyond that component. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G H : SimpleGraph V} {p c a x q : V} {C U Y Z S : Finset V}
    {L : Exterior X V D} {d e : D}

theorem Slice.hot_ready (h : Slice G p a U)
    (hpa : p ≠ a) (hb : ConnectedOn G univ 2) (hs : Subcubic G)
    (hc : c ∈ U) (he : L.Effective c) (h₂ : (neigh G c).card = 2)
    (h₃ : (neigh G a).card = 3)
    (hl : L.Linked p a) (ha : Exit L a d) (hp : Exit L p e)
    (hpair : ∀ i ∉ U, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hact : ∀ i ∉ U, i ∈ C → (neigh G i).card = 2 → L.Effective i)
    (hhot : ∀ S, Disjoint U S → p ∉ S → a ∉ S → Adaptive.Rich G S → ∃ i ∈ S, L.Effective i) :
    Realizable G L p a d e := by
  have hg := Shore.nonseparable hb hs
  by_cases hn : Interior G p a
  · have hreg : Region G p a := by
      refine ⟨hpa,hs,hn,?_,?_,?_⟩
      · obtain ⟨x,hx⟩ := h.attached hg hpa ⟨_,hc⟩
        exact ⟨x,h.inside _ (mem_inter.mp hx).2,mem_neigh.mp (mem_inter.mp hx).1⟩
      · obtain ⟨x,hx⟩ := h.rev.attached hg hpa.symm ⟨_,hc⟩
        exact ⟨x,h.inside _ (mem_inter.mp hx).2,mem_neigh.mp (mem_inter.mp hx).1⟩
      rintro S ⟨i,hi⟩ hp _
      exact hb S i (mem_univ _) hi p (mem_univ _) hp
    exact .inr (.inr (hreg.network (h.inside _ hc) he h₂ hl ha hp))
  obtain ⟨Y,hy,hY,hd⟩ := h.other hn
  obtain ⟨hu,_,hu'⟩ := h.bounds_hot hpa hb hs ⟨c,hc⟩ hy hY hd
  obtain ⟨hv,_,hv'⟩ := h.rev.bounds_hot hpa.symm hb hs ⟨c,hc⟩ hy.rev hY hd
  by_cases h₁ : 2 ≤ (neigh G a ∩ U).card
  · exact .inl (h.network hg hs hpa hc h₂ (hv' h₁).1 he ha hp)
  by_cases h₄ : 2 ≤ (neigh G p ∩ U).card
  · exact .inr (.inl ⟨(hu' h₄).2,h.rev.network hg hs hpa.symm hc h₂ (hu' h₄).1 he hp ha⟩)
  exact .inl (h.hot_path hn hpa hb hs hc he h₂ h₃ ha hp hpair hact hhot (by omega) (by omega))

theorem hot_outer (hb : ConnectedOn G univ 2) (hd : Subcubic G)
    (hpair : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hactive : ∀ i ∈ C, (neigh G i).card = 2 → L.Effective i)
    (hq : (neigh G q).card = 3)
    (hhot : ∀ S : Finset V, p ∉ S → q ∉ S → Adaptive.Rich G S → ∃ i ∈ S, L.Effective i)
    (hex : ∃ S : Finset V, p ∉ S ∧ q ∉ S ∧ Adaptive.Rich G S)
    (hne : p ≠ q) (hl : L.Linked p q) (ha : Exit L q d) (hp : Exit L p e) :
    Realizable G L p q d e := by
  obtain ⟨S,hsp,hsq,hr⟩ := hex
  obtain ⟨Z,hz,hm,hz'⟩ := minimize_rich hb hsp hr
  have hpz : p ∉ Z := fun h => hsp (hz h)
  have hqz : q ∉ Z := fun h => hsq (hz h)
  obtain ⟨H,hh,hb',c,hc,h₂,he⟩ := hm.localize hd (fun i _ => hpair i)
    (fun i _ => hactive i) (hhot Z hpz hqz hz')
  have hinner (v) (hv : v ∈ Z) : Inner p q v :=
    ⟨ne_of_mem_of_not_mem hv hpz,ne_of_mem_of_not_mem hv hqz⟩
  obtain ⟨U,hU,hcu⟩ := Slice.exists_of_inner H (hinner c hc)
  have hzu : Z ⊆ U := by
    intro i hi
    exact (flat hb' (hh.cut_self.trans hm.size) (· ∈ U) (fun i hi' j hj e =>
      ⟨fun h => hU.closed i h j (hinner j hj) e,
       fun h => hU.closed j h i (hinner i hi') e.symm⟩) c hc i hi).mp hcu
  have hr' : Realizable H L p q d e := by
    apply hU.hot_ready hne hb' (Shore.down hd hh.1) hcu he h₂
      (by rw [hh.neigh_eq hqz,hq]) hl ha hp (C:=C)
    · intro i hi hc
      have hin : i ∉ Z := fun h => hi (hzu h)
      rw [hh.neigh_eq hin] at hc
      obtain ⟨j,hj,k,hk,hjk,h₁,h₂⟩ := hpair i hc
      exact ⟨j,hj,k,hk,hjk,hh.2 _ _ h₁ (fun h => hin h.1),hh.2 _ _ h₂ (fun h => hin h.1)⟩
    · intro i hi h₁ h₂
      rw [hh.neigh_eq (fun h => hi (hzu h))] at h₂
      exact hactive _ h₁ h₂
    intro T ht htp htq hr
    obtain ⟨hd,v,hv,h₃⟩ := hr
    have hd' := ht.mono_left hzu
    rw [hh.cut hd'] at hd
    rw [hh.neigh_eq (disjoint_right.mp hd' hv)] at h₃
    exact hhot _ htp htq ⟨hd,v,hv,h₃⟩
  rcases hr' with h|⟨h,h'⟩|h
  · exact .inl (h.mono hh.1)
  · rw [hh.neigh_eq hpz] at h
    exact .inr (.inl ⟨h,h'.mono hh.1⟩)
  exact .inr (.inr (h.mono hh.1))

end Gap.Source
