import Poly.PruneBridgeSpec

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Gap.Labelled Gap.Circle.Stem Poly.Outer.Pruned
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {k : C.Piece}
    {v : Fin n} {P : Fin n → Finset X.Wire}

variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

theorem by_connected
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hc : ∀ e, ((encoding h hw).idx e).val ∈ D →
      ∃ H : SimpleGraph ↥(fiber (C.owner (X.a e))), Shore.ConnectedOn H univ 2 ∧
        ∀ x y, H.Adj x y → ∃ i, ((encoding h hw).idx i).val ∉ D ∧
          ((X.a i = x.val ∧ X.b i = y.val) ∨ (X.a i = y.val ∧ X.b i = x.val))) :
    Bypass h hw D := by
  intro e he U hu j
  let k := C.owner (X.a e)
  let x : ↥(fiber k) := ⟨X.a e,mem_fiber.mpr rfl⟩
  let y : ↥(fiber k) := ⟨X.b e,mem_fiber.mpr (hd _ he).symm⟩
  let Z := univ.filter fun v : ↥(fiber k) => v.val ∈ U
  have hz (v : ↥(fiber k)) : v ∈ Z ↔ v.val ∈ U := by simp [Z]
  obtain ⟨H,hs,ha⟩ := hc e he
  let E := (Z ×ˢ Zᶜ).filter (fun a => H.Adj a.1 a.2)
  have h₂ : 1 < E.card := by
    have hh : E.card = Shore.d H Z := by
      unfold E Shore.d Gap.cut
      rw [card_filter,sum_product]
      rfl
    rw [hh]
    by_cases h₁ : X.a e ∈ U
    · exact hs Z x (mem_univ _) ((hz x).mpr h₁) y (mem_univ _)
        (fun h => (hu.mp h₁) ((hz y).mp h))
    exact hs Z y (mem_univ _) ((hz y).mpr (of_not_not (fun h => h₁ (hu.mpr h))))
      x (mem_univ _) (fun h => h₁ ((hz x).mp h))
  have fetch (u : ↥(fiber k) × ↥(fiber k)) (hm : u ∈ E) :
      ∃ i, ((encoding h hw).idx i).val ∉ D ∧ u.1.val ∈ U ∧ u.2.val ∉ U ∧
        ((X.a i = u.1.val ∧ X.b i = u.2.val) ∨ (X.a i = u.2.val ∧ X.b i = u.1.val)) := by
    obtain ⟨hm,had⟩ := mem_filter.mp hm
    obtain ⟨i,hi,hx⟩ := ha _ _ had
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    exact ⟨i,hi,(hz _).mp h₁,fun h => (mem_compl.mp h₂) ((hz _).mpr h),hx⟩
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp h₂
  obtain ⟨i,hi,h₁,h₂,hi'⟩ := fetch a ha
  obtain ⟨m,hm,h₃,h₄,hm'⟩ := fetch b hb
  by_cases h₅ : i = j
  · have h₆ : m ≠ j := by
      intro h₇
      rw [h₅] at hi'
      rw [h₇] at hm'
      apply hne
      apply Prod.ext <;> apply Subtype.ext <;> grind
    refine ⟨m,hm,h₆,?_⟩
    rcases hm' with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f]
    · exact ⟨b.1.property,b.2.property,by simp [h₃,h₄]⟩
    exact ⟨b.2.property,b.1.property,by simp [h₃,h₄]⟩
  refine ⟨i,hi,h₅,?_⟩
  rcases hi' with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f]
  · exact ⟨a.1.property,a.2.property,by simp [h₁,h₂]⟩
  exact ⟨a.2.property,a.1.property,by simp [h₁,h₂]⟩

end Poly.Layout.Physical.Remote
