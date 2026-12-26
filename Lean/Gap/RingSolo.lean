import Gap.RingRigid

/-! # A single effective vertex cannot occur in a bridgeless wiring -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k : C.Piece}
  {R : Finset V} {c : ℝ}

attribute [local instance 2500] SetLike.instFintype
variable (X : Wiring C.packing G) (k : C.Piece)

open Slots Shore
variable {t : V}

theorem no_lone_site
    (hn : ∀ v ∈ fiber k, v ≠ t → ¬ X.Active k v) : ¬X.Active k t := by
  intro he
  let J := X.insideAt k t
  let P (v : V) := if v = t then J else ∅
  have hP : Bundle P X.a X.b := by
    intro v hv
    by_cases hu : v = t
    · subst v
      simp only [P,ite_true]
      exact ⟨filter_subset _ _,he⟩
    simp [P,hu] at hv
  have hJ : (P t).Nonempty := by
    obtain ⟨e,_,_,_,h,_⟩ := he
    simpa [P] using (show J.Nonempty from ⟨e,of_decide_eq_true h⟩)
  have hl := fun e => (X.physical e).ne
  obtain ⟨I,inst,p,B,hw,_,hh⟩ := Missing.bundles P X.a X.b hl hP X.expanded
  have hm := hh _ hJ
  have hz (i : I) : flag (P t) (B i) = false := by
    have h (v : V) (hv : v ≠ t) : Even (marks X.a X.b (fiber k) (B i) v) := by
      by_cases h : v ∈ fiber k
      · exact no_split_even hl (hw.even i) (filter_subset _ _) (hn v h hv)
      have hz : Missing.inner X.a X.b (fiber k) v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        simp only [Missing.inner,inc,mem_filter] at he
        grind
      simp [marks,hz]
    have hx := even_total (S:=fiber k) (B:=B i) hl
    rw [← add_sum_erase _ _ (mem_univ t),Nat.even_add] at hx
    have h₁ := hx.mpr (even_sum _ (fun v hv => h v (mem_erase.mp hv).1))
    simp only [flag,P,ite_true]
    exact decide_eq_false (fun hh => Nat.not_even_iff_odd.mpr hh h₁)
  simp only [hz,Bool.false_eq_true,ite_false,sum_const_zero] at hm
  norm_num at hm

lemma degree_range (hk : ¬Contraction.Plain k) (v : V) (hv : v ∈ fiber k) :
    (X.insideAt k v).card = 2 ∨ (X.insideAt k v).card = 3 := by
  have hu := X.small k C.subcubic v hv
  have hd := Contraction.degree (show ¬Contraction.Plain (Contraction.part C.packing v)
    by rw [mem_fiber.mp hv];exact hk)
  rw [← X.inner_card k v hv] at hd
  unfold insideAt at *
  omega

lemma rigid_or_shore (ht : t ∈ fiber k)
    (h₀ : ∀ e ∈ X.outs k, X.a e = t)
    (h₁ : ∀ i ∈ fiber k, C.Corner i → (X.insideAt k i).card = 2 → X.Active k i)
    (h₂ : ∀ i ∈ fiber k, i ≠ t → (X.insideAt k i).card = 3 → ¬ X.Active k i) :
    Source.RigidAt (Blocks.part C.packing (fiber k)) ⟨t,ht⟩ ∨
      ∃ T, X.NarrowShore k t T := by
  by_cases h : Source.RigidAt (Blocks.part C.packing (fiber k)) ⟨t,ht⟩
  · exact .inl h
  unfold Source.RigidAt at h
  push Not at h
  obtain ⟨S,hs,i,hi,hc,hl⟩ := h
  rw [X.vertex_measure k (Subset.refl _) i] at hc
  rw [X.cut_measure k (Subset.refl _)] at hl
  have hu : S.image Subtype.val ⊆ fiber k := by
    rintro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact u.property
  have hn : t ∉ S.image Subtype.val := by
    intro hm
    obtain ⟨u,hu,he⟩ := mem_image.mp hm
    exact hs ((show u = ⟨t,ht⟩ from Subtype.ext he) ▸ hu)
  refine .inr ⟨_,hu,hn,⟨_,mem_image_of_mem _ hi,hc⟩,by omega,?_,fun v hv => h₁ v (hu hv),
    fun v hv => h₂ v (hu hv) (fun he => hn (he ▸ hv))⟩
  intro e he
  by_contra hh
  exact hn ((h₀ e (mem_filter.mpr ⟨mem_univ _,hu he,hh⟩)) ▸ he)

end Gap.Ear.Wiring

