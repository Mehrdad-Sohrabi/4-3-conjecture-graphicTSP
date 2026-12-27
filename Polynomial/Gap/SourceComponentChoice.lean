import Gap.SourceComponentDelete

/-!
# Existence of a source deletion in a disconnected interior

Two distinct bridge directions from a cubic source to cubic corners
would require five attachments. There is room for at most four.
-/
noncomputable section
namespace Gap.Source
open Finset Slots Lines Shore
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p c a x y : V} {C U Y S : Finset V} {eff : V → Prop}

namespace Slice

theorem peel (h : Slice G p a U) (hg : Components G p a C eff)
    (hadj : G.Adj c x) (h₃ : (neigh G x).card = 3) (hn : ¬ CanDelete G p a c x U)
    (S : Finset V) (hs : S ⊆ U) (hcs : c ∈ S) (hxs : x ∈ S) :
    ∃ T ⊆ S, c ∈ T ∧ d G T < d G S ∧ ∀ y ∈ S, y ≠ x → G.Adj c y → y ∈ T := by
  have hp : p ∉ S := fun h' => (h.inside _ (hs h')).1 rfl
  have ha : a ∉ S := fun h' => (h.inside _ (hs h')).2 rfl
  have hbad : ¬ (∀ P : V → Prop, (∀ i ∈ U, ∀ j ∈ U, (breakAt G c x).Adj i j → (P i ↔ P j)) →
      ∀ i ∈ U, ∀ j ∈ U, P i ↔ P j) := by
    intro h'
    exact hn (.inl ⟨hs hxs,h₃,h.inside,fun i hi j hj e => h.closed i hi j hj e.1,h'⟩)
  push Not at hbad
  obtain ⟨P,hP,u,hu,v,hv,hsep⟩ := hbad
  have hcx : ¬(P c ↔ P x) := by
    intro h'
    suffices P u ↔ P v by tauto
    apply h.connected P _ _ hu _ hv
    intro i hi j hj he
    by_cases h1 : i = c ∧ j = x
    · grind
    by_cases h2 : i = x ∧ j = c
    · grind
    exact hP i hi j hj ⟨he,h1,h2⟩
  let B := univ.filter fun i => P i ↔ P c
  have hb (i : V) : i ∈ B ↔ (P i ↔ P c) := by simp [B]
  have hcb : c ∈ B := (hb _).mpr Iff.rfl
  have hxb : x ∉ B := fun hx => hcx ((hb _).mp hx).symm
  have hxs' := mem_inter.mpr ⟨hxs,mem_compl.mpr hxb⟩
  have hl := hg.away (S ∩ Bᶜ) (by simp [hp]) (by simp [ha]) x hxs' h₃
  have cross (i) (hi : i ∈ S ∩ B) (j) (hj' : j ∈ S ∩ Bᶜ) (he : G.Adj i j) :
      i = c ∧ j = x := by
    obtain ⟨his,hib⟩ := mem_inter.mp hi
    obtain ⟨hjs,hjb⟩ := mem_inter.mp hj'
    by_contra hn
    have hji : ¬(i = x ∧ j = c) := by grind
    have h' := hP i (hs his) j (hs hjs) ⟨he,hn,hji⟩
    exact mem_compl.mp hjb ((hb _).mpr (h'.symm.trans ((hb _).mp hib)))
  have hcb' := mem_inter.mpr ⟨hcs,hcb⟩
  have hf : flow G (S ∩ B) (S ∩ Bᶜ) = 1 := by
    unfold flow
    rw [sum_eq_single_of_mem c hcb',sum_eq_single_of_mem x hxs']
    · simp [m,hadj]
    · exact fun j hj hne => ite_eq_right fun he => hne (cross _ hcb' _ hj he).2
    intro i hi hne
    exact sum_eq_zero fun j hj => ite_eq_right fun he => hne (cross _ hi _ hj he).1
  have := Shore.split G S B
  refine ⟨S ∩ B,inter_subset_left,hcb',by omega,?_⟩
  intro y hy hyx he
  refine mem_inter.mpr ⟨hy,?_⟩
  by_contra hyb
  exact hyx (cross _ hcb' _ (mem_inter.mpr ⟨hy,mem_compl.mpr hyb⟩) he).2

theorem choice (h : Slice G p a U) (hg : Components G p a C eff)
    (hY : Slice G p a Y) (hn : Y.Nonempty) (hd : Disjoint U Y)
    (hc : c ∈ U) (h₃ : (neigh G c).card = 3)
    (hcol : ∀ i ∈ U, i ∈ C → (neigh G i).card = 3) :
    ∃ x, G.Adj c x ∧ CanDelete G p a c x U := by
  by_contra! hno
  have hbound (S) (hs : S ⊆ U) (hcs : c ∈ S) : 3 ≤ d G S :=
    hg.away S (fun hp => (h.inside _ (hs hp)).1 rfl)
       (fun ha => (h.inside _ (hs ha)).2 rfl) c hcs h₃
  have h₁ := (h.bounds hg ⟨c,hc⟩ hY hn hd).2.1
  have h₂ := (h.rev.bounds hg.rev ⟨c,hc⟩ hY.rev hn hd).2.1
  have ht := h.boundary hg.ne
  have hu := hbound U (Subset.refl _) hc
  have local_bound (i) (hi : G.Adj c i) (hi' : i ∉ U) :
      (i = p ∨ i = a) ∧ (neigh G i ∩ U).card ≤ 1 := by
    have hii : ¬ Inner p a i := fun hh => hi' (h.closed _ hc _ hh hi)
    have hh : i = p ∨ i = a := by unfold Inner at hii; tauto
    exact ⟨hh,by by_contra! he; exact hno i hi (.inr ⟨hii,he⟩)⟩
  have both (i j) (hi : G.Adj c i) (hj : G.Adj c j) (hne : i ≠ j) (hjc : j ∈ C) :
      i ∈ U := by
    by_contra hno'
    obtain ⟨hi',hl⟩ := local_bound _ hi hno'
    have hu' : d G U ≤ 3 := by rcases hi' with rfl|rfl <;> omega
    by_cases hj' : j ∈ U
    · obtain ⟨T,hs,hct,hle,_⟩ := h.peel hg hj (hcol _ hj' hjc) (hno j hj) U
        (Subset.refl _) hc hj'
      have := hbound _ hs hct
      omega
    obtain ⟨hj',hl'⟩ := local_bound _ hj hj'
    rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl <;> first | contradiction | omega
  obtain ⟨x,hx,y,hy,hxy,hcx,hcy⟩ := hg.pair c h₃
  have hxu := both _ _ hcx hcy hxy hy
  have hyu := both _ _ hcy hcx hxy.symm hx
  obtain ⟨T,hs,hct,hl,hr⟩ := h.peel hg hcx (hcol _ hxu hx) (hno x hcx) U
    (Subset.refl _) hc hxu
  obtain ⟨Z,hz,hcz,hk,_⟩ := h.peel hg hcy (hcol _ hyu hy) (hno y hcy) T
    hs hct (hr _ hyu hxy.symm hcy)
  have := hbound _ (hz.trans hs) hcz
  omega

theorem prepare (h : Slice G p a U) (hg : Components G p a C eff)
    (hY : Slice G p a Y) (hn : Y.Nonempty) (hd : Disjoint U Y)
    (hc : c ∈ U) (he : eff c) :
    ∃ H ≤ G, ∃ i ∈ U, eff i ∧ Slice H p a U ∧ TwoConnected H ∧
      (neigh H i).card = 2 ∧ neigh H a \ U = neigh G a \ U := by
  by_cases hx : ∃ i ∈ U, eff i ∧ (neigh G i).card = 2
  · obtain ⟨i,hi,he,h₂⟩ := hx
    exact ⟨G,le_rfl,i,hi,he,h,Shore.nonseparable hg.base hg.cubic,h₂,rfl⟩
  have cubic (i) (hi : i ∈ U) (he : (neigh G i).card = 2 → eff i) :
      (neigh G i).card = 3 := by
    have hl := hg.base {i} i (mem_univ _) (mem_singleton_self _) p (mem_univ _)
      (by simp [(h.inside _ hi).1.symm])
    rw [Shore.singleton] at hl
    have hu : (neigh G i).card ≤ 3 := hg.cubic i
    by_contra hh
    have h₂ : (neigh G i).card = 2 := by omega
    exact hx ⟨i,hi,he h₂,h₂⟩
  have h₃ := cubic _ hc (fun _ => he)
  obtain ⟨x,hx,hdx⟩ := h.choice hg hY hn hd hc h₃
    (fun i hi hC => cubic i hi (hg.active i hC))
  exact ⟨_,break_le _ _ _,c,hc,he,h.delete hg hY hn hd hc h₃ hx hdx⟩

end Slice
end Gap.Source
