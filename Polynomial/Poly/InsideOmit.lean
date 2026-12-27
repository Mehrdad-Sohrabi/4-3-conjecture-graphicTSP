import Poly.InsideTriple

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Gap.Circle Poly.Coupling.Source

lemma deficit_odd (e f y : Fin n) (hh : e ≠ f) :
    Odd (Coupling.Multi.deficit true e.val f.val y.val) ↔ y = e ∨ y = f := by
  by_cases h : y = e
  · subst y; simp [Coupling.Multi.deficit,Fin.val_inj,hh.symm]
  by_cases g : y = f
  · subst y; simp [Coupling.Multi.deficit,Fin.val_inj,hh]
  simp [Coupling.Multi.deficit,Fin.val_inj,h,g,Ne.symm h,Ne.symm g]

lemma trio_odd (e f g y : Fin n) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (A B D : Bool) (hs : Saturated A B D) :
    Odd (trioT e.val f.val g.val (omitted A B) y.val) ↔
    (y = e ∧ A) ∨ (y = f ∧ B) ∨ (y = g ∧ D) := by
  have h : (A = false ∧ B = true ∧ D = true) ∨ (A = true ∧ B = false ∧ D = true) ∨
      (A = true ∧ B = true ∧ D = false) := by
    unfold Saturated at hs
    revert hs
    cases A <;> cases B <;> cases D <;> decide
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · simpa [trioT,pairT,omitted,Coupling.Physical.terminals] using deficit_odd f g y fg
  · simpa [trioT,pairT,omitted,Coupling.Physical.terminals] using deficit_odd e g y eg
  · simpa [trioT,pairT,omitted,Coupling.Physical.terminals] using deficit_odd e f y ef

theorem wheel_flags (W : Wheel G k) {p q z : Fin (fiber k).card}
    (hp : p < q) (hq : q < z) (hs : X.activeSet W = {p,q,z})
    (B : X.Wire → Bool) (hb : ∀ y, Even (Gap.Source.chosen X.a X.b B y))
    (ht : Saturated (X.mark W B p) (X.mark W B q) (X.mark W B z))
    (y : Fin n) (hy : y ∈ fiber k) :
    Odd (trioT (W.point p).val (W.point q).val (W.point z).val
      (omitted (X.mark W B p) (X.mark W B q)) y.val) ↔
      Odd (Accounts.marks X.a X.b (fiber k) B y) := by
  have hinj : Function.Injective W.point := fun _ _ h => W.atPos.injective (Subtype.ext h)
  rw [trio_odd _ _ _ _ (hinj.ne hp.ne) (hinj.ne (hp.trans hq).ne) (hinj.ne hq.ne) _ _ _ ht]
  have H := X.odd_pattern W B hb hs (W.pos y)
  rw [W.point_pos (mem_fiber.mp hy)] at H
  rw [H]
  have e (i) : y = W.point i ↔ W.pos y = i :=
    by simpa only [W.point_pos (mem_fiber.mp hy)] using
      (show W.point (W.pos y) = W.point i ↔ W.pos y = i from hinj.eq_iff)
  simp only [e]

end Poly.Layout.Physical
