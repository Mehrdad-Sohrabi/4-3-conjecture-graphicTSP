import Gap.RingMeasure

/-! # Strict saving in a minimal two-edge shore that is not a cycle -/
namespace Gap.Ear.Wiring
attribute [local instance 2500] SetLike.instFintype
set_option maxHeartbeats 850000
open Finset Labelled Missing Accounts Contraction
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : Wiring C.packing G) (k : C.Piece)

open Slots Shore
variable {Z : Finset V}

lemma narrow_piece (hm : Narrow (H.a) (H.b) (fiber k) Z)
    (x y : ↥Z) (hne : x ≠ y)
    (hx : (Missing.inner (H.a) (H.b) Z x.val).card = 2)
    (hy : (Missing.inner (H.a) (H.b) Z y.val).card = 2)
    (heq : ∀ v ∈ Z, v ≠ x.val → v ≠ y.val →
      Missing.inner (H.a) (H.b) Z v = H.insideAt k v) :
    Source.Piece (Blocks.part C.packing Z) x y := by
  have hk : ¬Contraction.Plain k :=
    fun h => hne (Subtype.ext (h _ _ (mem_fiber.mp (hm.sub.1 x.property))
      (mem_fiber.mp (hm.sub.1 y.property))))
  have hst := hm.sturdy (sturdy_of_member (H.member k C.subcubic (three k hk)) (three k hk))
  have sub (S : Finset ↥Z) : S.image Subtype.val ⊆ Z := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact v.property
  refine ⟨hne,?_,Subcubic.part (show Subcubic C.packing from C.subcubic) _,
    (H.vertex_measure k hm.sub.1 x).trans hx,(H.vertex_measure k hm.sub.1 y).trans hy,?_⟩
  · intro S i _ hi j _ hj
    rw [H.cut_measure k hm.sub.1]
    exact hst _ ⟨sub S,fun h => hj (by simpa using h j.property)⟩
      ⟨i.val,mem_image_of_mem _ hi⟩
  intro S hxs hys i hi hh
  rw [H.cut_measure k hm.sub.1]
  let T := S.image Subtype.val
  have he (v) (hv : v ∈ T) : Missing.inner (H.a) (H.b) Z v = H.insideAt k v :=
    heq v (sub S hv) (fun e => hxs (by simpa [T,e] using hv)) (fun e => hys (by simpa [T,e] using hv))
  have hl : T ⊂ Z := ⟨sub S,fun h => hxs (by simpa [T] using h x.property)⟩
  have hi' : i.val ∈ T := mem_image_of_mem _ hi
  rw [H.vertex_measure k hm.sub.1,he _ hi'] at hh
  apply le_trans (hm.minimal T hl ⟨i.val,hi',hh⟩)
  apply card_le_card
  intro e hf
  obtain ⟨_,ha,hb,hsep⟩ := mem_filter.mp hf
  have hu : ∃ v ∈ T, H.a e = v ∨ H.b e = v := by
    by_cases h : H.a e ∈ T
    · exact ⟨_,h,.inl rfl⟩
    exact ⟨_,not_not.mp (mt hsep.mpr h),.inr rfl⟩
  obtain ⟨v,hv,hv'⟩ := hu
  have hh' : e ∈ H.insideAt k v := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv'⟩,ha,hb⟩
  rw [← he v hv] at hh'
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh').2.1,(mem_filter.mp hh').2.2,hsep⟩



lemma adjacent_in_cycle (hz : Z ⊆ fiber k) (x y : ↥Z)
    (h₁ : (H.insideAt k x.val).card = 3)
    (h₂ : (neigh (Blocks.part C.packing Z) x).card = 2)
    (h₃ : ∀ z : ↥Z, z ≠ x → z ≠ y → ¬C.Corner z.val) :
    (Blocks.part C.packing Z).Adj x y := by
  have hv := hz x.property
  have hc : C.Corner x.val := by
    by_contra h
    have hx := card_le_card (show neigh (Contraction.core C.packing) x.val ⊆ neigh C.packing x.val from
      fun _ he => mem_neigh.mpr (mem_neigh.mp he).1)
    have hd := C.units_small x.val
    rw [C.neighbors] at hd
    rw [C.packing_degree,not_nonempty_iff_eq_empty.mp h,card_empty] at hx
    rw [insideAt,H.inner_card k x.val hv] at h₁
    omega
  by_contra he
  have hu : (neigh (Blocks.part C.packing Z) x).image Subtype.val ⊆ Slots.kept C.m x.val := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    have hj := mem_neigh.mp hz
    exact Or.resolve_right (show C.packing.Adj x.val z.val from hj)
      (fun hr => h₃ z hj.ne.symm (fun h => he (h ▸ hj)) ⟨_,mem_neigh.mpr hr.symm⟩)
  have hh := (card_le_card hu).trans (C.full.kept_le x.val)
  rw [C.cap_corner hc,card_image_of_injective _ Subtype.val_injective,h₂] at hh
  omega



lemma narrow_strict (hm : Narrow (H.a) (H.b) (fiber k) Z)
    (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (x y : ↥Z) (hne : x ≠ y)
    (hx : (Missing.inner (H.a) (H.b) Z x.val).card = 2)
    (hy : (Missing.inner (H.a) (H.b) Z y.val).card = 2)
    (heq : ∀ v ∈ Z, v ≠ x.val → v ≠ y.val →
      Missing.inner (H.a) (H.b) Z v = H.insideAt k v)
    (h₃ : ∀ v ∈ Z, C.Corner v → (H.insideAt k v).card ≠ 2) :
    StrictPair G Z x y := by
  apply Cover.Augmentation.strict_in_host (C:=C)
  have h := H.narrow_piece k hm x y hne hx hy heq
  by_cases hh : ∃ i, (neigh (Blocks.part C.packing Z) i).card = 3
  · exact h.strict hh
  push Not at hh
  have hk : ¬Contraction.Plain k :=
    fun h => hne (Subtype.ext (h _ _ (mem_fiber.mp (hm.sub.1 x.property))
      (mem_fiber.mp (hm.sub.1 y.property))))
  have hd (z : ↥Z) : (neigh (Blocks.part C.packing Z) z).card = 2 := by
    have h₁ := h.subcubic z
    change (neigh (Blocks.part C.packing Z) z).card ≤ 3 at h₁
    have h₂ := hm.degree (sturdy_of_member (H.member k C.subcubic (three k hk)) (three k hk))
      (fun e => (H.physical e).ne) _ z.property
    rw [← H.vertex_measure k hm.sub.1 z] at h₂
    have := hh z
    omega
  have hn (z : ↥Z) (h₁ : z ≠ x) (h₂ : z ≠ y) : ¬C.Corner z.val := by
    intro hc
    apply h₃ _ z.property hc
    rw [← heq _ z.property (fun he => h₁ (Subtype.ext he)) (fun he => h₂ (Subtype.ext he))]
    exact (H.vertex_measure k hm.sub.1 z).symm.trans (hd z)
  have ha : (Blocks.part C.packing Z).Adj x y := by
    obtain ⟨v,hv,hhv⟩ := hm.branch
    let z : ↥Z := ⟨v,hv⟩
    have h₄ : (H.insideAt k z.val).card = 3 := hhv
    by_cases h₁ : z = x
    · rw [h₁] at h₄
      exact H.adjacent_in_cycle k hm.sub.1 x y h₄ (hd x) hn
    by_cases h₂ : z = y
    · rw [h₂] at h₄
      exact (H.adjacent_in_cycle k hm.sub.1 y x h₄ (hd y) (fun w hw hv => hn w hv hw)).symm
    rw [← heq _ z.property (fun he => h₁ (Subtype.ext he)) (fun he => h₂ (Subtype.ext he)),
      ← H.vertex_measure k hm.sub.1 z,hd z] at h₄
    contradiction
  exact h.cycle hd ha (Cover.Augmentation.long_cycle k hm.sub.1 hr hex x y hne ha hd hn)

end
end Gap.Ear.Wiring
