import Gap.AdaptiveTutte

/-! # Odd shores after deleting the endpoints of a prescribed edge -/
noncomputable section
namespace Gap.Adaptive.Obstruction
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
variable {J : MGraph} {b d e : J.Edge} {z c : ℕ}

lemma keep_even (h : Primitive J) (ha : Joins b z c) :
    Even (Nat.card ↥(keep J z c)) := by
  obtain ⟨hz,hc,hne⟩ := vertices h.wf ha
  obtain ⟨M,hM,_⟩ := h.avoiding b
  have h₁ := sum_degIn_verts h.wf M
  rw [sum_congr rfl (fun v hv => hM v (List.mem_toFinset.mp hv)),sum_const,
    smul_eq_mul,mul_one] at h₁
  have hs : ({z,c} : Finset ℕ) ⊆ J.verts.toFinset := by
    intro i hi; simp only [mem_insert,mem_singleton] at hi; simp only [List.mem_toFinset];grind
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,keep,card_sdiff_of_subset hs,card_pair hne]
  rw [Nat.even_iff]
  omega

lemma violation {H : SimpleGraph ↥(keep J z c)}
    (h : Even (Nat.card ↥(keep J z c))) {U : Set ↥(keep J z c)}
    (hu : H.IsTutteViolator U) :
    U.ncard + 2 ≤ ((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard := by
  have ht := SimpleGraph.odd_ncard_oddComponents ((⊤ : H.Subgraph).deleteVerts U).coe
  have hn : Nat.card ↥((⊤ : H.Subgraph).deleteVerts U).verts = Uᶜ.ncard := by
    rw [Nat.card_coe_set_eq]
    congr 1
    ext v; simp
  rw [hn] at ht
  have hv := U.ncard_add_ncard_compl
  unfold SimpleGraph.IsTutteViolator at hu
  rw [Nat.even_iff] at h
  simp only [Nat.odd_iff] at ht
  omega

theorem barrier_of_not_match (h : Primitive J) (hs : SimpleStars J)
    (ha : Joins b z c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hn : ¬ ∃ N, IsPerfectMatching J N ∧ N b ∧ ¬ N d ∧ ¬ N e) :
    ∃ (I : Type) (_ : Fintype I) (B : Finset ℕ) (O : I → Finset ℕ), Barrier J z c d e B O := by
  let H := reduce J z c d e
  have hno : ¬∃ M : H.Subgraph, M.IsPerfectMatching := by
    rintro ⟨M,hM⟩
    exact hn (lift_match hs ha hbd hbe hM)
  rw [SimpleGraph.tutte] at hno
  push Not at hno
  obtain ⟨U,hU⟩ := hno
  let T := (⊤ : H.Subgraph).deleteVerts U
  let I := ↥T.coe.oddComponents
  let : Fintype I := Fintype.ofFinite _
  let B : Finset ℕ := insert z (insert c (U.toFinset.image Subtype.val))
  let val : ↥T.verts → ℕ := fun v => v.val.val
  have inj : Function.Injective val := fun u v huv => Subtype.ext (Subtype.ext huv)
  let O (i : I) := i.val.supp.toFinset.image val
  have mem (i : I) (v : ↥T.verts) :
      val v ∈ O i ↔ T.coe.connectedComponentMk v = i.val := by
    unfold O
    rw [mem_image,← SimpleGraph.ConnectedComponent.mem_supp_iff]
    constructor
    · rintro ⟨w,hw,he⟩; obtain rfl := inj he; exact Set.mem_toFinset.mp hw
    · exact fun hv => ⟨v,Set.mem_toFinset.mpr hv,rfl⟩
  have repr (i : I) (v) (hv : v ∈ O i) : ∃ w, val w = v := by
    obtain ⟨u,_,heq⟩ := mem_image.mp hv
    exact ⟨u,heq⟩
  have avoids (v : ↥T.verts) : val v ∉ B := by
    have hu : v.val ∉ U := v.property.2
    have hk := (mem_keep _).mp v.val.property
    simp [B,val,hk.2.1,hk.2.2,hu]
  have ins (u : ℕ) (hu : u ∈ J.verts) (hb : u ∉ B) : ∃ w, val w = u := by
    have hz : u ≠ z := fun hh => hb (hh.symm ▸ mem_insert_self _ _)
    have hc : u ≠ c := fun hh => hb (hh.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
    let v : ↥(keep J z c) := ⟨u,(mem_keep _).mpr ⟨hu,hz,hc⟩⟩
    have hv : v ∉ U := fun hh => hb (mem_insert_of_mem (mem_insert_of_mem
      (mem_image.mpr ⟨v,Set.mem_toFinset.mpr hh,rfl⟩)))
    exact ⟨⟨v,Set.mem_univ _,hv⟩,rfl⟩
  obtain ⟨hz,hc,hne⟩ := vertices h.wf ha
  refine ⟨I,inferInstance,B,O,?_,mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),
    ?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hz
    rcases mem_insert.mp hu with rfl|hu
    · exact hc
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact (mem_keep _).mp v.property |>.1
  · have hi : U.ncard + 2 ≤ Fintype.card I := by
      rw [← Nat.card_eq_fintype_card]
      unfold I
      rw [Nat.card_coe_set_eq]
      exact violation (keep_even h ha) hU
    have h₁ := card_insert_le z (insert c (U.toFinset.image Subtype.val))
    have h₂ := card_insert_le c (U.toFinset.image Subtype.val)
    rw [card_image_of_injective _ Subtype.val_injective,← Set.ncard_eq_toFinset_card'] at h₂
    unfold B
    omega
  · intro i
    rw [show O i = _ from rfl,card_image_of_injective _ inj,← Set.ncard_eq_toFinset_card']
    exact i.property
  · intro i v hv
    obtain ⟨w,rfl⟩ := repr i v hv
    exact ((mem_keep _).mp w.val.property).1
  · intro i v hv
    obtain ⟨w,rfl⟩ := repr i v hv
    exact avoids w
  · intro i j v hi hj
    obtain ⟨w,rfl⟩ := repr i v hi
    exact Subtype.ext (((mem i w).mp hi).symm.trans ((mem j w).mp hj))
  · intro f hfd hfe h₁ h₂ i
    obtain ⟨u,hu⟩ := ins _ (h.wf.fst_mem f) h₁
    obtain ⟨v,hv⟩ := ins _ (h.wf.snd_mem f) h₂
    have hne' : u.val ≠ v.val := by
      intro he
      exact h.wf.fst_ne_snd f (hu.symm.trans ((congrArg Subtype.val he).trans hv))
    have hadj : T.coe.Adj u v := by
      rw [SimpleGraph.Subgraph.coe_adj]
      exact SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨u.property.1,u.property.2,v.property.1,
        v.property.2,SimpleGraph.Subgraph.top_adj.mpr ⟨hne',f,hfd,hfe,.inl hu.symm,.inr hv.symm⟩⟩
    rw [← hu,← hv,mem,mem,SimpleGraph.ConnectedComponent.sound hadj.reachable]

end Gap.Adaptive.Obstruction
