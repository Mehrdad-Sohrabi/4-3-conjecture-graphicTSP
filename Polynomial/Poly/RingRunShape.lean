import Poly.RingRunCritical

/-! # The obstruction to active corners in the internal-gate schedule -/
namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k r : C.Piece} {a b : ↥(fiber k)} {v : Fin n}

/-- If an inactive fixed vertex occurs, every exit starts there.
In particular two distinct departure sites preclude this case. -/
theorem inactive_fixed (hm : Normal X r) (hv : v ∈ C.fixedSites k) (hi : ¬X.Active k v) :
    v ∈ (X.outs k).image X.a ∧ ∀ e ∈ X.outs k, X.a e = v := by
  have hs := (hm.2.2.1 k v hv).resolve_right hi
  refine ⟨hs,?_⟩
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hs
  intro j hj
  by_contra h
  let x : ↥(fiber k) := ⟨X.a i,(mem_filter.mp hi').2.1⟩
  let y : ↥(fiber k) := ⟨X.a j,(mem_filter.mp hj).2.1⟩
  have hn : x ≠ y := fun e => h (congrArg Subtype.val e.symm)
  exact hi (X.linked_active C.subcubic hi' hj (p:=x) (q:=y) rfl rfl hn (hm.2.2.2.1 k _ hi' _ hj))

def ClosedGate (X : Wiring C.packing G) (k : C.Piece) :=
  (∃ v ∈ C.designatedCorners k, ¬X.Active k v) ∨
  ∃ v ∈ C.fixedSites k, ¬ X.Active k v ∧ v ∈ (X.outs k).image X.a ∧
    ∀ e ∈ X.outs k, X.a e = v

theorem effective_or_closed (hm : Normal X r) (k : C.Piece) :
    X.EffectiveCorners k ∨ ClosedGate X k := by
  by_cases he : X.EffectiveCorners k
  · exact .inl he
  unfold EffectiveCorners at he
  push Not at he
  obtain ⟨i,hi,hc,hd,ha⟩ := he
  by_cases h : Gap.Slots.kept C.m i = ∅
  · exact .inr (.inl ⟨i,mem_filter.mpr ⟨hi,hc,h⟩,ha⟩)
  rw [insideAt,X.inner_card k _ hi] at hd
  have hh : i ∈ C.fixedSites k := mem_filter.mpr ⟨hi,hc,hd,h⟩
  exact .inr (.inr ⟨i,hh,ha,inactive_fixed hm hh ha⟩)

theorem active_count_ne_one (X : Wiring C.packing G) (k : C.Piece) :
    (activeVertices X k).card ≠ 1 := by
  intro hc
  obtain ⟨x,he⟩ := card_eq_one.mp hc
  have hh := mem_filter.mp (show x ∈ activeVertices X k by simp [he])
  apply X.no_lone_site k _ hh.2
  intro y hy hn ha
  have : y ∈ activeVertices X k := mem_filter.mpr ⟨hy,ha⟩
  exact hn (mem_singleton.mp (he ▸ this))

theorem ring_shape (ha : Mandate.Remaining X r k) (ho : ¬ C.Ordinary k) :
    Mandate.Critical C k ∧
    ((k = r ∧ Mandate.ShortSource X k ∧ C.fixedSites k = ∅) ∨
     (k ≠ r ∧ X.Admissible k ∧ Mandate.Short X k)) := by
  rcases ha with ⟨hk,h₀,hc,hf⟩|⟨_,h,_⟩|⟨hk,_,hh,h⟩
  · exact ⟨hc,.inl ⟨hk,h₀,hf⟩⟩
  · exact (ho h).elim
  obtain ⟨hs,hc⟩ := h.resolve_right no_hard_circle
  exact ⟨hc,.inr ⟨hk,hh,hs⟩⟩

theorem ring_exit_cost (hm : Normal X r) (ho : ¬ C.Ordinary k)
    (hx : ¬ (k = r ∨ (X.outs k).card ≤ C.allowance k + 2)) :
    k ≠ r ∧ X.ProtectedTriple k ∧ C.allowance k = 0 ∧ (X.outs k).card = 3 := by
  push Not at hx
  obtain ⟨hn,hb⟩ := hx
  rcases hm.2.2.2.2 k hn ho with ⟨hg,_⟩|ht
  · have := hg.2.2.1
    omega
  have h₃ := (Mandate.hold_triple (hm.2.2.2.1 k) ht).2
  exact ⟨hn,ht,by omega,by omega⟩

end Poly.Layout.Physical
