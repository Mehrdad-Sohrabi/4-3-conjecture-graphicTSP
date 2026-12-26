import Gap.RingQuiet

/-! # A quiet ring may have an ineffective degree-two corner at its only exit -/
noncomputable section
namespace Gap.Source
open Finset Slots Shore
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p x t : V}

theorem RigidAt.close (h : RigidAt G t) (hg : ConnectedOn G univ 2)
    (hd : Subcubic G) (he : G.Adj p x)
    (hp : (neigh G p).card = 3) (hx : (neigh G x).card = 3) :
    ∃ m, Tour G m ∧ 3 * length m ≤ 4 * ((Fintype.card V : ℝ) - 1) := by
  by_cases hh : ∃ i, i ≠ p ∧ i ≠ x ∧ (neigh G i).card = 3
  · exact h.tour hg hd he hp hx hh
  push Not at hh
  let K := Lines.breakAt G p x
  have hK := h.piece hg hd he hp hx
  have hc (i) : (neigh K i).card = 2 := by
    by_cases hi : i = p
    · exact hi ▸ hK.left
    by_cases hj : i = x
    · exact hj ▸ hK.right
    have hl := hK.base {i} i (mem_univ _) (mem_singleton_self _) p (mem_univ _) (by simp [Ne.symm hi])
    have hu : (neigh G i).card ≤ 3 := hd i
    have h₀ := hh i hi hj
    have h₁ := away he hi (Ne.symm hj)
    rw [Shore.singleton,Shore.singleton] at h₁
    rw [Shore.singleton] at hl
    change (neigh (Lines.breakAt G p x) i).card = 2
    omega
  have hd' (i) : deg (m K) i = 2 := by
    simp only [deg,m,← card_filter]
    exact hc _
  have ht : Tour K (m K) := by
    refine ⟨fun i j => by simp [m,K.adj_comm i j],fun i j h => ite_eq_right h,
      fun i => by rw [hd']; decide,?_⟩
    rintro S ⟨i,hi⟩ hne
    obtain ⟨j,hj⟩ : ∃ j, j ∉ S := by by_contra! hh; exact hne (eq_univ_of_forall hh)
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (hK.base S i (mem_univ _) hi j (mem_univ _) hj)
  have hn : 4 ≤ Fintype.card V := by
    have hf : neigh G p ⊂ univ :=
      ⟨subset_univ _,fun h => (mem_neigh.mp (h (mem_univ p))).ne rfl⟩
    have hle := card_lt_card hf
    rw [hp,card_univ] at hle
    exact hle
  have hl : length (m K) = (Fintype.card V : ℝ) := by simp [length,hd']
  exact ⟨_,ht.mono (break_le _ _ _),by linarith [show (4:ℝ) ≤ Fintype.card V by exact_mod_cast hn]⟩

end Gap.Source


namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k : C.Piece}
  {R : Finset V} {c : ℝ}

attribute [local instance 2500] SetLike.instFintype
variable (X : Wiring C.packing G) (k : C.Piece)

open Slots

lemma closed_offsite (hr : C.RingMember k) (t : ↥(fiber k))
    (ha : ∀ i ∈ fiber k, i ≠ t.val → C.Corner i → (X.insideAt k i).card = 3)
    (h : Source.RigidAt (Blocks.part C.packing (fiber k)) t) :
    ∃ m, Tour (Blocks.part C.packing (fiber k)) m ∧
      3 * length m ≤ base k - 4 := by
  have hk := nonplain_ring k hr

  obtain ⟨i,hi,hc,hit⟩ : ∃ i, C.owner i = k ∧ C.Corner i ∧ i ≠ t.val := by
    obtain ⟨v,hv,hc⟩ := hr
    by_cases h : v = t.val
    · obtain ⟨w,hw⟩ := hc
      have he := mem_neigh.mp hw
      exact ⟨w,(C.ring_together he.reachable).symm.trans hv,
        ⟨v,mem_neigh.mpr he.symm⟩,h ▸ he.ne.symm⟩
    exact ⟨_,hv,hc,h⟩
  obtain ⟨a,h₁,hat⟩ : ∃ a, C.F.Adj i a ∧ a ≠ t.val := by
    obtain ⟨a,b,hab,hh⟩ := card_eq_two.mp (C.two_corner hc)
    by_cases h : a = t.val
    · exact ⟨b,mem_neigh.mp (by rw [hh];simp),h ▸ hab.symm⟩
    exact ⟨a,mem_neigh.mp (by rw [hh];simp),h⟩
  let u : ↥(fiber k) := ⟨i,mem_fiber.mpr hi⟩
  let v : ↥(fiber k) := ⟨a,mem_fiber.mpr ((C.ring_together h₁.reachable).symm.trans hi)⟩
  have eq (y : ↥(fiber k)) (hne : y.val ≠ t.val) (hc : C.Corner y.val) :
      (neigh (Blocks.part C.packing (fiber k)) y).card = 3 :=
    (X.vertex_measure k (Subset.refl _) y).trans (ha _ y.property hne hc)
  have he : (Blocks.part C.packing (fiber k)).Adj u v := (C.red h₁).1
  obtain ⟨m,hm,hl⟩ := h.close (X.internal_connected k hk)
    (Subcubic.part (show Subcubic C.packing from C.subcubic) _) he (eq u hit hc)
    (eq v hat ⟨i,mem_neigh.mpr h₁.symm⟩)
  rw [Fintype.card_coe] at hl
  exact ⟨m,hm,by unfold base;linarith⟩

variable {t : V}
lemma rigid_away (ht : t ∈ fiber k)
    (h₀ : ∀ e ∈ X.outs k, X.a e = t)
    (h₁ : ∀ i ∈ fiber k, i ≠ t → C.Corner i → (X.insideAt k i).card = 2 → X.Active k i)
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
  refine .inr ⟨_,hu,hn,⟨_,mem_image_of_mem _ hi,hc⟩,by omega,?_,fun v hv => h₁ v (hu hv) (fun he => hn (he ▸ hv)),
    fun v hv => h₂ v (hu hv) (fun he => hn (he ▸ hv))⟩
  intro e he
  by_contra hh
  exact hn ((h₀ e (mem_filter.mpr ⟨mem_univ _,hu he,hh⟩)) ▸ he)

theorem inactive_offsite (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (hd : X.Down k) (ht : t ∈ fiber k)
    (h₀ : ∀ e ∈ X.outs k, X.a e = t) (hu : (X.outs k).card ≤ 1)
    (ha : ∀ i ∈ fiber k, i ≠ t → C.Corner i → (X.insideAt k i).card = 2 → X.Active k i)
    (hn : ∀ v ∈ fiber k, v ≠ t → ¬ X.Active k v)
    (he : R = if X.outs k = ∅ then {t} else ∅) :
    GateCan G X.a X.b (fiber k) R X.level (base k - 4 * R.card) := by
  have hk := nonplain_ring k hr
  have hp : Missing.ports X.a X.b (fiber k) t = X.outs k := by
    ext e
    constructor
    · intro h
      obtain ⟨_,he,hb⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _,he.symm ▸ ht,hb⟩
    intro h
    exact mem_filter.mpr ⟨mem_univ _,h₀ _ h,(mem_filter.mp h).2.2⟩
  rcases X.rigid_away k ht h₀ ha (fun i hi h _ => hn i hi h) with hg|⟨T,hT⟩
  · have hi (i) (hi : i ∈ fiber k) (h' : i ≠ t) (hc : C.Corner i) : (X.insideAt k i).card = 3 := by
      apply (X.degree_range k hk i hi).resolve_left
      intro h
      exact hn i hi h' (ha _ hi h' hc h)
    obtain ⟨m,hm,hl⟩ := X.closed_offsite k hr _ hi hg
    have hres : Disjoint (fiber k) R → ∃ e ∈ X.outs k, (fun _ : X.Wire => true) e = true := by
      intro h
      by_cases h' : X.outs k = ∅
      · rw [he,ite_eq_left h'] at h
        exact (disjoint_left.mp h ht (mem_singleton_self _)).elim
      obtain ⟨e,he'⟩ := ne_empty_iff_nonempty.mp h'
      exact ⟨e,he',rfl⟩
    apply GateCan.mono (closed_at (r:=fun _ => true) X.physical hd hres
      (K:=Blocks.part C.packing (fiber k)) (fun _ _ h => C.packing_host h) hn hm)
    change 3 * length m + (∑ e ∈ X.outs k, price (fun _ => true) e) ≤ _
    by_cases h' : X.outs k = ∅
    · simpa [he,h'] using hl
    obtain ⟨e,h₁⟩ := card_eq_one.mp (show (X.outs k).card = 1 from
      le_antisymm hu (Nat.one_le_iff_ne_zero.mpr (mt card_eq_zero.mp h')))
    rw [he,ite_eq_right h',h₁,sum_singleton]
    simp only [card_empty,Nat.cast_zero,mul_zero,sub_zero,price,ite_true]
    linarith
  apply X.ring_shore k hr hex hd ht _ hT (by rw [hp];exact he)
  refine ⟨hp.symm ▸ hu,?_⟩
  intro v hv hvt
  have hz : Missing.ports X.a X.b (fiber k) v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    obtain ⟨_,he,hb⟩ := mem_filter.mp h
    exact hvt (he.symm.trans (h₀ _ (mem_filter.mpr ⟨mem_univ _,he.symm ▸ hv,hb⟩)))
  rw [hz,card_empty,add_zero]
  exact X.small k C.subcubic _ hv

end Gap.Ear.Wiring

