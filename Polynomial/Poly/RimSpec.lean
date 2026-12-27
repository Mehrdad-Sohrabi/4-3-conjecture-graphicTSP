import Poly.RimSelect
import Gap.AdaptivePeripheral

/-! # Correctness of both local reroutings in a primitive cubic graph

The existential local lemmas of the ratio project certify that a label
passes the starting test. Each step uses one new vertex or stabilizes.
In the stable state the separator lemma forces the complement to be
exactly the desired induced rim.
-/
namespace Poly.Rim
open GraphicTSP Finset Gap.Adaptive Gap.Adaptive.Peripheral
variable {G : MGraph} {a b : G.Edge} {d : List ℕ} {z y c : ℕ}

theorem trial (h : G.WF) (ha : Joins a z y) (d : List ℕ) :
    route G a.val d ↔ Route a d.toFinset z y := by
  rw [route_iff h]
  change Route a d.toFinset (G.ends a).1 (G.ends a).2 ↔ _
  rcases ha with he|he
  · rw [he]
  · rw [he]
    exact ⟨Route.flip,Route.flip⟩

theorem eligible (h : G.WF) (ha : Joins a z y) (d : List ℕ) (i : ℕ) :
    i ∈ candidates G a.val d ↔ Touch G d.toFinset i ∧ Route a (insert i d.toFinset) z y := by
  rw [candidates,List.mem_filter,Bool.and_eq_true,touch_iff,trial h ha,List.toFinset_cons]
  exact ⟨fun t => t.2,fun t => ⟨t.1.vert h,t⟩⟩

theorem run (h : G.WF) (ha : Joins a z y) (k : ℕ)
    (hs : d.toFinset ⊆ G.verts.toFinset) (ht : Together G d.toFinset)
    (hr : Route a d.toFinset z y) :
    let U := ((step (G,a.val))^[k] d).toFinset
    d.toFinset ⊆ U ∧ U ⊆ G.verts.toFinset ∧ Together G U ∧ Route a U z y := by
  induction k with
  | zero => exact ⟨Subset.rfl,hs,ht,hr⟩
  | succ k ih =>
    let v := (step (G,a.val))^[k] d
    obtain ⟨hd,hv,ht',hr'⟩ := ih
    rw [Function.iterate_succ_apply']
    change d.toFinset ⊆ (step (G,a.val) v).toFinset ∧ _
    obtain ⟨he,hf,_⟩ := enlarge (a:=a.val) hv
    refine ⟨hd.trans he,hf,?_⟩
    change Together G (step (G,a.val) v).toFinset ∧ Route a (step (G,a.val) v).toFinset z y
    cases hh : candidates G a.val v with
    | nil =>
      rw [show step (G,a.val) v = v by simp [step,hh]]
      exact ⟨ht',hr'⟩
    | cons i is =>
      obtain ⟨hh',hi⟩ := (eligible h ha v i).mp (by simp [hh])
      rw [step_eq _ _ hv hh]
      exact ⟨ht'.add hh',hi⟩

theorem local_max (h : G.WF) (ha : Joins a z y)
    (hs : d.toFinset ⊆ G.verts.toFinset) (ht : Together G d.toFinset)
    (hr : Route a d.toFinset z y) :
    let U := (grow ((G,a.val),d)).toFinset
    d.toFinset ⊆ U ∧ U ⊆ G.verts.toFinset ∧ Together G U ∧ Route a U z y ∧
      ∀ v, Touch G U v → ¬ Route a (insert v U) z y := by
  let ds := G.verts.filter fun i => d.contains i
  have hds : ds.toFinset = d.toFinset := by
    ext i
    simp [ds]
    simpa using (show i ∈ d.toFinset → i ∈ G.verts.toFinset from fun hi => hs hi)
  have hi : ds.toFinset ⊆ G.verts.toFinset := hds.symm ▸ hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := run h ha G.verts.length hi (by rwa [hds]) (by rwa [hds])
  refine ⟨hds ▸ h₁,h₂,h₃,h₄,?_⟩
  intro v hv hm
  have hq := (eligible h ha (grow ((G,a.val),d)) v).mpr ⟨hv,hm⟩
  have hnil : grow ((G,a.val),d) = (step (G,a.val))^[G.verts.length] ds := rfl
  rw [hnil,exhausted _ _ hi (by omega)] at hq
  contradiction

theorem correct (h : Primitive G) (hs : SimpleStars G) (hc : ThreeConnected G)
    (hb : Joins b z c) (hsub : d.toFinset ⊆ G.verts.toFinset)
    (ht : Together G d.toFinset) (hcp : c ∈ d.toFinset)
    (hex : ∃ S, z ∈ S ∧ InducedRim G S ∧ Disjoint S d.toFinset) :
    let T := (solve ((G,z),d)).toFinset
    Disjoint T d.toFinset ∧ RimAt G z T := by
  obtain ⟨S,hz,H,hd⟩ := hex
  obtain ⟨y₀,_,a₀,h₀,_,he₀⟩ := H.follow hz b
  have hr₀ := route_of_rim h.wf H hd he₀ h₀
  obtain ⟨a,he,ha,hr₁⟩ := chosen (G:=G) (z:=z) (d:=d) ⟨a₀,
    (Obstruction.incident_ends he₀ _).mpr (.inl rfl),(trial h.wf he₀ d).mpr hr₀⟩
  obtain ⟨y,ha'⟩ : ∃ y, Joins a z y := by
    rcases ha with h₁|h₂
    · exact ⟨(G.ends a).2,Or.inl (Prod.ext h₁ rfl)⟩
    · exact ⟨(G.ends a).1,Or.inr (Prod.ext rfl h₂)⟩
  let V := (grow ((G,a.val),d)).toFinset
  obtain ⟨hDV,sub,hT,hr,hm⟩ := local_max h.wf ha' hsub ht ((trial h.wf ha' d).mp hr₁)
  have hz' : Touch G V z := ⟨hr.1,c,hDV hcp,b,hb⟩
  obtain ⟨T,sep,hi,H',conn⟩ := rim_of_route h hs ha' hr
  have eq : G.verts.toFinset \ T = V := by
    ext v
    rw [mem_sdiff]
    refine ⟨fun hv => ?_,fun hv => ⟨sub hv,disjoint_left.mp sep.symm hv⟩⟩
    by_contra hn
    have touch := touches h.wf hc ⟨c,hDV hcp⟩ sub ha' hz' hr hm (List.mem_toFinset.mp hv.1) hn
    exact hm _ touch (route_of_rim h.wf H' (by
      apply disjoint_left.mpr
      intro i h_i hi'
      rcases mem_insert.mp hi' with rfl|hiv
      · exact hv.2 h_i
      · exact disjoint_left.mp sep h_i hiv) ha' hi)
  have ho : (solve ((G,z),d)).toFinset = T := by
    unfold solve
    rw [he]
    ext v
    have hv : v ∈ T → v ∈ G.verts := H'.verts h.wf v
    have hm' : v ∈ V ↔ v ∈ G.verts ∧ v ∉ T := by rw [← eq]; simp
    simp only [V,List.mem_toFinset] at hm'
    simp [rim,hm']
    tauto
  rw [ho]
  exact ⟨sep.mono_right hDV,InducedRim.inside hi ((Obstruction.incident_ends ha' _).mpr (.inl rfl)),
    H',conn,eq.symm ▸ hT⟩

theorem first (h : Primitive G) (hs : SimpleStars G) (hc : ThreeConnected G)
    (hb : Joins b z c) :
    let T := (solve ((G,z),[c])).toFinset
    RimAt G z T ∧ c ∉ T := by
  obtain ⟨U,hz,hn,H⟩ := Gap.Adaptive.Shortcut.initial_rim h hs hb
  have ht : Together G {c} := by
    intro u hu v hv
    simp only [mem_singleton] at hu hv
    subst u v
    exact MGraph.Linked.refl _ _
  have hh := correct (d:=[c]) h hs hc hb
    (by simpa using (Obstruction.vertices h.wf hb).2.1) (by simpa using ht)
    (by simp) ⟨U,hz,H,by simpa using hn⟩
  exact ⟨hh.2,by simpa using hh.1⟩

theorem second (h : Primitive G) (hs : SimpleStars G) (hc : ThreeConnected G)
    (hb : Joins b z c) (H : RimAt G z d.toFinset) {U : Finset ℕ}
    (hd : Disjoint d.toFinset U) (hcU : c ∈ U) (K : InducedRim G U) :
    let T := (solve ((G,c),d)).toFinset
    Disjoint d.toFinset T ∧ RimAt G c T := by
  have hh := correct h hs hc (show Joins b c z from Or.symm hb)
    (fun i hi => List.mem_toFinset.mpr (H.induced.verts h.wf i hi)) H.connected
    H.contains ⟨U,hcU,K,hd.symm⟩
  exact ⟨hh.1.symm,hh.2⟩

end Poly.Rim
