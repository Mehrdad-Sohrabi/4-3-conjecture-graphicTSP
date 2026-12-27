import Gap.SourceMobileReduced

/-! A minimal shore containing an active source. Two adjacent cubic
vertices in this shore cannot be separated by a two-edge cut of the
whole member. Thus an internal red edge can be omitted before ordering
the entire member. -/
noncomputable section
namespace Gap.Source
open Finset Slots Shore
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {Z C : Finset V} {v u : V}

structure MinimalShore (G : SimpleGraph V) (Z : Finset V) : Prop where
  base : ConnectedOn G univ 2
  proper : Z ≠ univ
  size : d G Z = 2
  minimal : ∀ T ⊂ Z, ∀ i ∈ T, (neigh G i).card = 3 → 3 ≤ d G T

namespace MinimalShore
variable (h : MinimalShore G Z)
include h

theorem side (S : Finset V) (hv : v ∈ Z) (hu : u ∈ Z)
    (hc : (neigh G v).card = 3) (hvs : v ∈ S) (hus : u ∉ S)
    {x : V} (hx : x ∉ Z) (hx' : x ∉ S) : 3 ≤ d G S := by
  have h₁ := h.minimal (Z ∩ S) ⟨inter_subset_left,fun hh => hus (mem_inter.mp (hh hu)).2⟩
    v (mem_inter.mpr ⟨hv,hvs⟩) hc
  have h₂ := h.base (Zᶜ ∩ Sᶜ) x (mem_univ _) (by simp [hx,hx']) v (mem_univ _) (by simp [hv])
  have h₃ := submod G Z S
  rw [h.size] at h₃
  omega

theorem safe (hv : v ∈ Z) (hu : u ∈ Z)
    (hc : (neigh G v).card = 3) (hd : (neigh G u).card = 3) : Safe G v u := by
  obtain ⟨x,hx⟩ : ∃ x, x ∉ Z := by by_contra! hh; exact h.proper (eq_univ_of_forall hh)
  intro S hvs hus
  by_cases hx' : x ∈ S
  · rw [← Shore.flip]
    exact h.side _ hu hv hd (mem_compl.mpr hus) (by simp [hvs]) hx (by simp [hx'])
  exact h.side S hv hu hc hvs hus hx hx'

theorem retained (hv : v ∈ Z) (hc : (neigh G v).card = 3)
    (hp : ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj v j ∧ G.Adj v k) :
    ∃ j ∈ C, j ∈ Z ∧ G.Adj v j := by
  obtain ⟨i,hi,j,hj,hij,hvi,hvj⟩ := hp
  by_cases hi' : i ∈ Z
  · exact ⟨i,hi,hi',hvi⟩
  by_cases hj' : j ∈ Z
  · exact ⟨j,hj,hj',hvj⟩
  have hlt := transfer G hv hi' hj' hij hvi hvj (by rwa [Shore.singleton])
  rw [h.size] at hlt
  by_cases hn : Z.erase v = ∅
  · have he : Z = {v} := by rw [← insert_erase hv,hn,insert_empty_eq]
    have := h.size
    rw [he,Shore.singleton,hc] at this
    contradiction
  obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp hn
  exact (hlt.not_ge (h.base _ x (mem_univ _) hx v (mem_univ _) (notMem_erase _ _))).elim

theorem prepare (hd : Subcubic G) {A : V → Prop}
    (hp : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (ha : ∀ i ∈ Z, i ∈ C → (neigh G i).card = 2 → A i)
    (he : ∃ i ∈ Z, A i) :
    ∃ H ≤ G, TwoConnected H ∧ ∃ c ∈ Z, (neigh H c).card = 2 ∧ A c := by
  by_cases hu : ∃ i ∈ Z, (neigh G i).card = 2 ∧ A i
  · exact ⟨G,le_rfl,nonseparable h.base hd,hu⟩
  obtain ⟨x,hx⟩ : ∃ x, x ∉ Z := by by_contra! hh; exact h.proper (eq_univ_of_forall hh)
  have cub (i) (hi : i ∈ Z) (h₀ : (neigh G i).card = 2 → A i) : (neigh G i).card = 3 := by
    have hl := h.base {i} i (mem_univ _) (mem_singleton_self _) x (mem_univ _)
      (by simpa using (ne_of_mem_of_not_mem hi hx).symm)
    rw [Shore.singleton] at hl
    have hh : (neigh G i).card ≤ 3 := hd i
    have hn : (neigh G i).card ≠ 2 := fun h₂ => hu ⟨i,hi,h₂,h₀ h₂⟩
    omega
  obtain ⟨v,hv,he⟩ := he
  have hc := cub v hv (fun _ => he)
  obtain ⟨u,hu',hu,hadj⟩ := h.retained hv hc (hp _ hc)
  have hs := h.safe hv hu hc (cub u hu (ha _ hu hu'))
  exact ⟨Lines.breakAt G v u,break_le _ _ _,nonseparable (hs.delete h.base hadj)
    (down hd (break_le _ _ _)),v,hv,by rw [← Shore.singleton,ends hadj (by rwa [Shore.singleton])],he⟩

end MinimalShore
end Gap.Source

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z : Finset V}

lemma minimal_shore (h : Narrow X.a X.b (fiber k) Z) :
    MinimalShore (inside k) (Blocks.shore (fiber k) Z) := by
  obtain ⟨i,hi,hi₀⟩ := not_subset.mp h.sub.2
  obtain ⟨j,hj,_⟩ := h.branch
  have hk : ¬Contraction.Plain k := fun hp =>
    hi₀ ((hp j i (mem_fiber.mp (h.sub.1 hj)) (mem_fiber.mp hi)) ▸ hj)
  have h₃ : 3 ≤ Fintype.card ↥(fiber k) := by rw [Fintype.card_coe];exact three k hk
  have h₂ := member_twoConnected C.subcubic k
  have h₁ : (Blocks.shore (fiber k) Z).image Subtype.val = Z := by
    ext v
    exact ⟨fun h => by obtain ⟨x,hx,rfl⟩ := mem_image.mp h;exact Blocks.mem_shore.mp hx,
      fun hv => mem_image.mpr ⟨⟨v,h.sub.1 hv⟩,Blocks.mem_shore.mpr hv,rfl⟩⟩
  refine ⟨Source.base (h₂.connected h₃) (h₂.bridgeless h₃),?_,?_,?_⟩
  · intro he
    exact hi₀ (Blocks.mem_shore.mp
      (show (⟨i,hi⟩ : ↥(fiber k)) ∈ Blocks.shore (fiber k) Z by rw [he];simp))
  · rw [X.cut_measure k Subset.rfl,h₁]
    exact h.size
  intro T ht v hv hc
  rw [X.vertex_measure k Subset.rfl] at hc
  rw [X.cut_measure k Subset.rfl]
  apply h.minimal _ _ ⟨_,mem_image_of_mem _ hv,hc⟩
  rw [← h₁]
  exact ⟨image_mono Subtype.val ht.1,fun he => ht.2 (fun _ hi => by simpa using he (mem_image_of_mem Subtype.val hi))⟩

lemma prepared_of_narrow (h : Narrow X.a X.b (fiber k) Z)
    (ho : ∀ e, X.a e ∈ Z → X.b e ∈ fiber k)
    (ha : ∀ v ∈ Z, C.Corner v → (X.insideAt k v).card = 2 → X.Active k v)
    (he : ∃ v ∈ Z, X.Active k v) : X.Prepared k := by
  obtain ⟨i,hi,hi'⟩ := not_subset.mp h.sub.2
  obtain ⟨j,hj,he⟩ := he
  have hk : ¬Contraction.Plain k := fun hp =>
    hi' ((hp j i (mem_fiber.mp (h.sub.1 hj)) (mem_fiber.mp hi)) ▸ hj)
  have hs : Subcubic C.packing := C.subcubic
  have hr := (X.minimal_shore h).prepare (hs.part _) (A:=(X.face k).Effective) (ring_pair (C:=C) hk)
    (fun i hv hh h₂ => X.face_active i.property
      (ha _ (Blocks.mem_shore.mp hv) (mem_filter.mp hh).2 ((X.vertex_measure k Subset.rfl i).symm.trans h₂)))
    ⟨⟨j,h.sub.1 hj⟩,Blocks.mem_shore.mpr hj,X.face_active _ he⟩
  obtain ⟨H,hh,hg,c,hc,h₂,he⟩ := hr
  refine ⟨H,hh,hg,c,?_,h₂,he⟩
  intro hp
  obtain ⟨e,he,heq⟩ := mem_image.mp hp
  exact (mem_filter.mp he).2.2 (ho e (heq.symm ▸ Blocks.mem_shore.mp hc))

end Gap.Ear.Wiring
