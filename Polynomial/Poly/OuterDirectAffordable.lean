import Poly.OuterDirectSimple

/-! # A structural case with no defect charges

A nonroot member with one exit or with a protected pair requires at
most two units. The root requires none, giving the additive saving.
-/

namespace Poly.Outer.Direct
open Finset Gap Gap.Ear Gap.Contraction Gap.Missing
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {P : Fin n → Finset X.Wire}
    {z : Outer.Input} {v : Fin n}

theorem affordable (he : ∀ k : C.Piece, X.outs k = ∅ ↔ v ∈ fiber k)
    (hp : ∀ k, (X.outs k).card ≤ 1 ∨ (X.outs k).card = 2 ∧ Held X P k) :
    (∑ k, units X P k {v}) + 2 ≤ 2 * Fintype.card C.Piece := by
  let r : C.Piece := C.owner v
  have hh (k : C.Piece) (_ : k ∈ univ) :
      units X P k {v} + (if k = r then 2 else 0) ≤ 2 := by
    by_cases hk : k = r
    · have hv : v ∈ fiber k := mem_fiber.mpr hk.symm
      have hd : ¬ Disjoint (fiber k) {v} := fun h =>
        disjoint_left.mp h hv (mem_singleton_self _)
      rw [units,ite_eq_right (fun h => hd h.1),(he k).mpr hv,ite_eq_left hk]
      simp
    rw [ite_eq_right hk,add_zero,units]
    rcases hp k with h|⟨h,h'⟩
    · split <;> omega
    simp [h,h']
  have h := sum_le_sum hh
  rw [sum_add_distrib] at h
  simpa [mul_comm] using h

theorem protected_system (X : Wiring C.packing G) (w : Outer.Encoding X.a X.b z.1)
    (P : Fin n → Finset X.Wire) (v : Fin n) (hw : ∀ i, w.name i = i.val)
    (hq : Outer.Requests w z.2 P) (hb : Bundle P X.a X.b)
    (ho : ∀ k, X.Down k)
    (hc : ∀ k : C.Piece, (∃ i, fiber k = {i}) ∨
      (∀ i ∈ fiber k, (X.insideAt k i).card = 2) ∧ 4 ≤ (fiber k).card)
    (he : ∀ k : C.Piece, X.outs k = ∅ ↔ v ∈ fiber k)
    (hp : ∀ k, (X.outs k).card ≤ 1 ∨ (X.outs k).card = 2 ∧ Held X P k) :
    Simple C z :=
  ⟨X,w,P,v,hw,hq,hb,ho,hc,he,(affordable he hp).trans (Nat.le_add_right _ _)⟩

end Poly.Outer.Direct
