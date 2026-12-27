import Gap.Pivot

/-! # Which outside paths are preserved by changing the tail of an exit? -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

namespace Redirect
variable (h : X.Redirect A)
include h

omit [DecidableEq V] in
lemma constant_off {S : Finset V} (hs : ∀ e, A e ≠ v → X.b e ≠ v → (A e ∈ S ↔ X.b e ∈ S))
    (he : part M x = part M y) (hx : part M x ≠ part M v) : x ∈ S ↔ y ∈ S := by
  have hh := Contraction.same.mp he
  clear he
  rw [SimpleGraph.reachable_iff_reflTransGen] at hh
  induction hh with
  | refl => rfl
  | @tail y z ht he ih =>
    have hy : part M y ≠ part M v := fun h => hx ((Contraction.same.mpr
      (by rw [SimpleGraph.reachable_iff_reflTransGen]; exact ht)).trans h)
    have hy' : y ≠ v := by rintro rfl; exact hy rfl
    have hz : z ≠ v := by rintro rfl; exact hy (internal.mp he).2
    obtain ⟨e,heq⟩ := X.kept he
    apply ih.trans
    apply (same_iff heq _).mp
    have hfix : A e = X.a e := h.fixed _ (by
      have := (internal.mp he).2
      change X.a e = y ∧ X.b e = z ∨ X.a e = z ∧ X.b e = y at heq
      grind)
    change X.a e ∈ S ↔ X.b e ∈ S
    rw [← hfix]
    change X.a e = y ∧ X.b e = z ∨ X.a e = z ∧ X.b e = y at heq
    apply hs <;> grind

lemma avoid (hc : Subcubic M) (he : part M x = part M y)
    (hx : x ≠ v) (hy : y ≠ v) : Outside A X.b v x y := by
  by_cases hm : part M x = part M v
  · by_cases hp : Contraction.Plain (part M v)
    · exact (hx (hp _ _ hm rfl)).elim
    have hn := X.member (part M v) hc (three _ hp)
    intro S hs
    apply Separation.two_iff.mp hn.noCut (⟨v,mem_fiber.mpr rfl⟩ : ↥(fiber (part M v)))
      (fun u => u.val ∈ S) _ ⟨x,mem_fiber.mpr hm⟩ ⟨y,mem_fiber.mpr (he.symm.trans hm)⟩
      (fun e => hx (congrArg Subtype.val e)) (fun e => hy (congrArg Subtype.val e))
    intro e he hf
    have hf₀ := h.fixed e.val ((mem_fiber.mp e.property.1).trans (mem_fiber.mp e.property.2).symm)
    change X.a e.val ∈ S ↔ X.b e.val ∈ S
    rw [← hf₀]
    exact hs _ (fun h => he (Subtype.ext (hf₀.symm.trans h))) (fun h => hf (Subtype.ext h))
  exact fun _ hs => h.constant_off hs he hm

lemma lift_safe (hc : Subcubic M) {P : X.Wire → Bool}
    (hf : ∀ e, A e = v ↔ X.a e = v) (hs : Safe X.a X.b v P) : Safe A X.b v P := by
  have lift {e : X.Wire} {x} (ht : Touch X.a X.b v e x) :
      ∃ y, Touch A X.b v e y ∧ Outside A X.b v y x := by
    rcases ht with ⟨ha,hb⟩|⟨hb,rfl⟩
    · exact ⟨_,.inl ⟨(hf _).mpr ha,hb⟩,fun _ _ => Iff.rfl⟩
    exact ⟨_,.inr ⟨hb,rfl⟩,h.avoid hc (h.same e) (hb ▸ h.loopless e) (hb ▸ (X.physical e).ne)⟩
  obtain ⟨e,d,i,j,he,hd,hi,hj,hw⟩ := hs
  obtain ⟨u,hu,hi'⟩ := lift hi
  obtain ⟨w,hw',hj'⟩ := lift hj
  refine ⟨e,d,u,w,he,hd,hu,hw',fun S hS => (hi' S hS).trans (Iff.trans ?_ (hj' S hS).symm)⟩
  apply hw
  intro f ha hb
  have hn := mt (hf f).mp ha
  exact (h.avoid hc (h.same f) hn ha S hS).symm.trans (hS f hn hb)

end Redirect
end Gap.Ear.Wiring
