import Gap.AdaptiveRoute

/-! # Nonseparating induced cycles at the two distinguished vertices

Starting from any rim avoiding a connected set, enlarge that set
as far as possible while keeping a detour through the first edge.
Every boundary vertex is then a separator for the detour. Three-vertex
connectivity forces all remaining vertices onto the new induced rim.
-/
noncomputable section
namespace Gap.Adaptive.Peripheral
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
variable {J : MGraph} {a b : J.Edge} {D U S : Finset ℕ} {x y z c : ℕ}

structure RimAt (J : MGraph) (z : ℕ) (S : Finset ℕ) : Prop where
  contains : z ∈ S
  induced : InducedRim J S
  connected : Together J S
  complement : Together J (J.verts.toFinset \ S)

theorem enlarge (h : Primitive J) (hs : SimpleStars J) (hc : ThreeConnected J)
    (H : InducedRim J U) (hd : Disjoint U D) (hd' : D ⊆ J.verts.toFinset)
    (ht : Together J D) (hb : Joins b z c) (hz : z ∈ U) (hcp : c ∈ D) :
    ∃ T, Disjoint T D ∧ RimAt J z T := by
  obtain ⟨y,_,a,ha,_,ha'⟩ := H.follow hz b
  let F := J.verts.toFinset.powerset.filter fun V =>
    D ⊆ V ∧ Together J V ∧ Route a V z y
  have hne : F.Nonempty := ⟨D,mem_filter.mpr ⟨mem_powerset.mpr hd',Subset.rfl,ht,
    route_of_rim h.wf H hd ha' ha⟩⟩
  obtain ⟨V,hV,hmax⟩ := exists_max_image F card hne
  obtain ⟨hV,hDV,hT,hr⟩ := mem_filter.mp hV
  have sub := mem_powerset.mp hV
  have hm (i) (hi : Touch J V i) : ¬Route a (insert i V) z y := by
    intro hr'
    have hv : insert i V ∈ F := mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (List.mem_toFinset.mpr (hi.vert h.wf)) sub),
      hDV.trans (subset_insert _ _),hT.add hi,hr'⟩
    have hh := hmax _ hv
    rw [card_insert_of_notMem hi.1] at hh
    omega
  have hz' : Touch J V z := ⟨hr.1,c,hDV hcp,b,hb⟩
  obtain ⟨T,sep,hi,H',conn⟩ := rim_of_route h hs ha' hr
  have eq : J.verts.toFinset \ T = V := by
    ext v
    rw [mem_sdiff]
    refine ⟨fun hv => ?_,fun hv => ⟨sub hv,disjoint_left.mp sep.symm hv⟩⟩
    by_contra hn
    have touch := touches h.wf hc ⟨c,hDV hcp⟩ sub ha' hz' hr hm (List.mem_toFinset.mp hv.1) hn
    exact hm _ touch (route_of_rim h.wf H' (by
      apply disjoint_left.mpr
      intro i hi hi'
      rcases mem_insert.mp hi' with rfl|hiv
      · exact hv.2 hi
      · exact disjoint_left.mp sep hi hiv) ha' hi)
  exact ⟨T,sep.mono_right hDV,InducedRim.inside hi ((Obstruction.incident_ends ha' _).mpr (.inl rfl)),
    H',conn,eq.symm ▸ hT⟩

theorem source (h : Primitive J) (hs : SimpleStars J) (hc : ThreeConnected J)
    (hb : Joins b z c) : ∃ S, RimAt J z S ∧ c ∉ S := by
  obtain ⟨U,hz,hn,H⟩ := Shortcut.initial_rim h hs hb
  have htt : Together J {c} := by
    intro u hu v hv
    simp only [mem_singleton] at hu hv
    subst u v
    exact MGraph.Linked.refl _ _
  obtain ⟨S,hS,H'⟩ := enlarge h hs hc H (by simpa using hn : Disjoint U {c})
    (singleton_subset_iff.mpr (List.mem_toFinset.mpr (Obstruction.vertices h.wf hb).2.1))
    htt hb hz (mem_singleton_self _)
  exact ⟨S,H',by simpa using hS⟩

theorem sink (h : Primitive J) (hs : SimpleStars J) (hc : ThreeConnected J)
    (hb : Joins b z c) (H : RimAt J z S) (hd : Disjoint S U) (hcU : c ∈ U)
    (K : InducedRim J U) : ∃ T, Disjoint S T ∧ RimAt J c T := by
  obtain ⟨T,hT,K'⟩ := enlarge h hs hc K hd.symm
    (fun i hi => List.mem_toFinset.mpr (H.induced.verts h.wf i hi)) H.connected
    (show Joins b c z from Or.symm hb) hcU H.contains
  exact ⟨T,hT.symm,K'⟩

end Gap.Adaptive.Peripheral
