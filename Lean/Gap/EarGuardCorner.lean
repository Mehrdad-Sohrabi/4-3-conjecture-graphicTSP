import Gap.EarGuardLinked

/-! # Every unfunded thin corner off the exits is active.
With two different exits this includes the exit corners themselves. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Missing Contraction Circle.Stem Cover
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}

lemma ForestActive.off {X : Wiring C.packing G} (h : X.ForestActive) (h₀ : C.allowance k = 0)
    (i : V) (hi : i ∈ fiber k) (hc : C.Corner i) (hd : (X.insideAt k i).card = 2) :
    i ∈ (X.outs k).image X.a ∨ X.Active k i := by
  have hx : ¬C.Exceptional k := fun h => by have := C.exceptional_allowance h; omega
  apply h k i
  rw [insideAt,X.inner_card k i hi] at hd
  refine mem_filter.mpr ⟨hi,hc,hd,?_⟩
  intro hh
  have ha := C.designated_allowance hx
  have hb := card_pos.mpr (show (C.designatedCorners k).Nonempty from
    ⟨i,mem_filter.mpr ⟨hi,hc,hh⟩⟩)
  omega

lemma ForestActive.pair {X : Wiring C.packing G} (h : X.ForestActive) (h₀ : C.allowance k = 0)
    (hl : X.LinkedExits k) (hp : X.Separate k) (hn : (X.outs k).card = 2) :
    X.EffectiveCorners k := by
  intro i hi hc hd
  rcases h.off h₀ i hi hc hd with h|h
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < ((X.outs k).erase e).card by
      rw [card_erase_of_mem he,hn];decide)
    have hd' := mem_erase.mp hd
    exact X.linked_active C.subcubic he hd'.2 (p:=⟨_,(mem_filter.mp he).2.1⟩)
      (q:=⟨_,(mem_filter.mp hd'.2).2.1⟩) rfl rfl
      (fun h => hd'.1 (hp hd'.2 he (congrArg Subtype.val h.symm))) (hl _ he _ hd'.2)
  exact h

lemma ForestActive.closed {X : Wiring C.packing G} (h : X.ForestActive) (h₀ : C.allowance k = 0)
    (hn : X.outs k = ∅) : X.EffectiveCorners k := by
  intro i hi hc hd
  exact (h.off h₀ i hi hc hd).resolve_left (by simp [hn])

end Gap.Ear.Wiring
