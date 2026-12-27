import Poly.MarkHold

/-! # Either the order mode or the circuit mode covers a funded circular member -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {G : MGraph} {v : Fin n} {q : Bool}
  {s w : List ℕ} {P : Fin n → Finset X.Wire} {c : ℝ}

noncomputable section

theorem round_target (hl : X.LinkedExits k) (ht : X.Admissible k) (hc : C.circlePart k)
    (hf : X.Free k) : Price X k false (base k + 2 * C.allowance k) := by
  have hp : ¬Contraction.Plain k := by
    intro h
    obtain ⟨i,hi,_⟩ := singleton_vertex (X:=X) h
    have hs := hc.2
    rw [hi,card_singleton] at hs
    omega
  rcases ht with ⟨hg,hp'⟩|ht
  · rcases regular_or_cubic hp hg.2.1 hg.2.2.1 (hp' hp) with hl'|⟨_,hh⟩
    · exact .inl ⟨hp,Target.mono (free_light hp hg.2.2.1 hf hl') (by simp)⟩
    obtain ⟨e,he⟩ := card_pos.mp hg.2.1
    have hi := (mem_filter.mp he).2.1
    have h₃ := hh.2.2 _ he
    rw [insideAt,X.inner_card k _ hi,hc.1 _ hi] at h₃
    contradiction
  apply triple_price hl ht
  intro e d f hout _ _ _ _
  have hi := (mem_filter.mp (show f ∈ X.outs k by simp [hout])).2.1
  rw [surcharge,ite_eq_left hf,insideAt,X.inner_card k _ hi,hc.1 _ hi]
  simp

theorem round_count (ht : X.Admissible k) : ((X.outs k).image X.a).card ≤ 2 := by
  rcases ht with ⟨hg,_⟩|⟨_,_,e,d,f,hout,_,he,hne,_⟩
  · exact card_image_le.trans hg.2.2.1
  simp [hout,← he,hne]

theorem circle_alternative (ha : X.ForestActive) (hl : X.LinkedExits k)
    (ht : X.Admissible k) (hc : C.circlePart k) :
    Price X k false (base k + 2 * C.allowance k) ∨ Physical.charge X v k ≤ 2 + C.allowance k ∨
    (ShortCircuit X k ∧ C.fixedSites k ⊆ (X.outs k).image X.a ∧ (C.fixedSites k).card ≤ 2) := by
  by_cases hf : X.Free k
  · exact .inl (round_target hl ht hc hf)
  by_cases hs : ShortCircuit X k
  · have hh : C.fixedSites k ⊆ (X.outs k).image X.a :=
      by_contra fun h => hf (forest_free ha h)
    exact .inr (.inr ⟨hs,hh,(card_le_card hh).trans (round_count ht)⟩)
  have hp : ¬Contraction.Plain k := by
    intro h
    obtain ⟨i,hi,_⟩ := singleton_vertex (X:=X) h
    have ht' := hc.2
    rw [hi,card_singleton] at ht'
    omega
  exact .inr (.inl (circuit_units hl ht hp hs))

end
end Poly.Layout.Mandate
