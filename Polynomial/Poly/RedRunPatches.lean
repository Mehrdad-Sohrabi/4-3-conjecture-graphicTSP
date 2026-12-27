import Poly.RedRunOptions

/-! # Active vertices in minimal rich shores always admit thinning -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k : C.Piece}
  {p q t c : ↥(fiber k)} {S T : Finset ↥(fiber k)}

theorem red_not_thin (X : Wiring C.packing G) (hr : C.RingMember k)
    (hh : ¬CanThin (Contraction.inside k) c) :
    (neigh (Contraction.inside k) c).card = 3 ∧ ¬Removable (Contraction.inside k) c := by
  have hd := X.degree_range k (nonplain_ring k hr) c.val c.property
  rw [← X.vertex_measure k Subset.rfl c] at hd
  exact ⟨hd.resolve_left (fun h => hh (.inl h)),fun h => hh (.inr h)⟩

theorem red_patch_outside (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (hs : Rich (Contraction.inside k) S) (hp : p ∉ S) (hq : q ∉ S)
    (hf : ∀ i ∈ S, i ∈ corners C k → (neigh (Contraction.inside k) i).card = 3)
    (ha : ∀ i ∈ S, X.Active k i.val → ¬CanThin (Contraction.inside k) i) :
    ∃ U ⊆ S, RedPatch X k p q U := by
  have hn := nonplain_ring k hr
  obtain ⟨Z,hZ,hm⟩ := X.shrink_rich hn hs hp
  let U := Blocks.shore (fiber k) Z
  have hur : U ⊆ S := by
    intro i hi
    simpa using hZ (Blocks.mem_shore.mp hi)
  have hu := X.minimal_shore hm
  have h₁ (v : V) (hv : v ∈ Z) (hc : C.Corner v) : (X.insideAt k v).card ≠ 2 := by
    let i : ↥(fiber k) := ⟨v,hm.sub.1 hv⟩
    have h₃ := hf i (hur (Blocks.mem_shore.mpr hv)) (mem_filter.mpr ⟨mem_univ _,hc⟩)
    rw [X.vertex_measure k Subset.rfl] at h₃
    exact ne_of_eq_of_ne h₃ (by decide)
  obtain ⟨x,y,a,b,hxy,ha',hb',hx,hy,hprep⟩ := X.red_prepare hr hex hm h₁
  refine ⟨U,hur,mt (@hur _) hp,mt (@hur _) hq,?_,hu.size,?_⟩
  · intro i hi hact
    obtain ⟨hc,hnr⟩ := red_not_thin X hr (ha i (hur hi) hact)
    obtain ⟨j,hj,hj',he⟩ := hu.retained hi hc (ring_pair hn i hc)
    exact hnr ⟨j,he,hu.safe hi hj' hc (hf j (hur hj') hj)⟩
  intro n f A hA
  exact Detached.realize hA hu.base hu.size hxy ha' hb' hx hy hprep

theorem red_patch_away (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (hf : ∀ i ∈ corners C k, i ≠ t → (neigh (Contraction.inside k) i).card = 3)
    (ha : ∀ i : ↥(fiber k), i ≠ t → X.Active k i.val → ¬CanThin (Contraction.inside k) i)
    (he : X.Active k c.val) (hne : c ≠ t)
    (hp : p = t ∨ X.Active k p.val) (hq : q = t ∨ X.Active k q.val) :
    ∃ U, RedPatch X k p q U := by
  have hn := nonplain_ring k hr
  have hb := X.internal_connected k hn
  obtain ⟨hc,hnr⟩ := red_not_thin X hr (ha c hne he)
  obtain ⟨S,hs,h₀⟩ := red_rich_away hb (ring_pair hn) hf hc hnr
  obtain ⟨U,_,hu,hv,hi,hcut,hprep⟩ := red_patch_outside (X:=X) hr hex hs h₀ h₀
    (fun i h₁ h₂ => hf i h₂ (ne_of_mem_of_not_mem h₁ h₀))
    (fun i h₁ => ha i (ne_of_mem_of_not_mem h₁ h₀))
  refine ⟨U,?_,?_,hi,hcut,hprep⟩
  · exact hp.elim (fun h => h.symm ▸ hu) fun h₁ h₂ => hi p h₂ h₁
  exact hq.elim (fun h => h.symm ▸ hv) fun h₁ h₂ => hi q h₂ h₁

end Poly.Layout.Physical
