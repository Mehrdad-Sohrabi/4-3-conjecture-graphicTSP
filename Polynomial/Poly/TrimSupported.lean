import Poly.TrimSupport

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}
theorem by_supported
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hc : ∀ e, ((encoding h hw).idx e).val ∈ D →
      ∃ H : SimpleGraph ↥(fiber (C.owner (X.a e))), Supports X (C.owner (X.a e)) H ∧
        ∀ x y, H.Adj x y → ∃ i, ((encoding h hw).idx i).val ∉ D ∧
          ((X.a i = x.val ∧ X.b i = y.val) ∨ (X.a i = y.val ∧ X.b i = x.val))) :
    Detour h hw D := by
  intro e he U hu j hjU
  let k := C.owner (X.a e)
  let x : ↥(fiber k) := ⟨X.a e,mem_fiber.mpr rfl⟩
  let y : ↥(fiber k) := ⟨X.b e,mem_fiber.mpr (hd _ he).symm⟩
  let Z := univ.filter fun v : ↥(fiber k) => v.val ∈ U
  have hz (v : ↥(fiber k)) : v ∈ Z ↔ v.val ∈ U := by simp [Z]
  obtain ⟨H,hs,ha⟩ := hc e he
  let E := (Z ×ˢ Zᶜ).filter (fun a => H.Adj a.1 a.2)
  have hh : E.card = Shore.d H Z := by
    unfold E Shore.d Gap.cut
    rw [card_filter,sum_product]
    rfl
  have ha' := enough_edges (x:=x) (y:=y) hs hu Z hz
  rw [← hh] at ha'
  have fetch (u : ↥(fiber k) × ↥(fiber k)) (hm : u ∈ E) :
      ∃ i, ((encoding h hw).idx i).val ∉ D ∧ u.1.val ∈ U ∧ u.2.val ∉ U ∧
        ((X.a i = u.1.val ∧ X.b i = u.2.val) ∨ (X.a i = u.2.val ∧ X.b i = u.1.val)) := by
    obtain ⟨hm,had⟩ := mem_filter.mp hm
    obtain ⟨i,hi,hx⟩ := ha _ _ had
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    exact ⟨i,hi,(hz _).mp h₁,fun h => (mem_compl.mp h₂) ((hz _).mpr h),hx⟩
  by_cases h₂ : 1 < E.card
  case neg =>
    obtain ⟨u,hu⟩ := card_pos.mp ha'.1
    obtain ⟨i,hi,h₁,h₃,hi'⟩ := fetch u hu
    by_cases he : i = j
    · subst j
      exfalso
      apply h₂
      apply ha'.2
      apply hjU hi
      · rcases hi' with ⟨e,f⟩|⟨e,f⟩ <;> rw [e]
        · exact u.1.property
        exact u.2.property
      rcases hi' with ⟨e,f⟩|⟨e,f⟩ <;> rw [f]
      · exact u.2.property
      exact u.1.property
    refine ⟨i,hi,he,?_⟩
    rcases hi' with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f]
    · exact ⟨u.1.property,u.2.property,by simp [h₁,h₃]⟩
    exact ⟨u.2.property,u.1.property,by simp [h₁,h₃]⟩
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
