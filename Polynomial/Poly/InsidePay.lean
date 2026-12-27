import Poly.InsidePair

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

noncomputable def internalDemand (X : Wiring C.packing G) (r k : C.Piece) :=
  (X.outs k).card + if k = r then 2 else 1

noncomputable def internalPrice (X : Wiring C.packing G) (r k : C.Piece) (m : ℕ) :=
  limit r k + 2 * ((internalDemand X r k : ℝ) - C.allowance k - m)

def InternalDue (X : Wiring C.packing G) (r k : C.Piece) : Prop :=
  ∃ m, InternalLevel X k m ∧ internalDemand X r k ≤ C.allowance k + m

theorem internal_price (hv : C.owner v = r) (m : ℕ) :
    4 * ((fiber k).card : ℝ) - 2*(m : ℝ) + toll X P v k ≤ internalPrice X r k m := by
  unfold internalPrice internalDemand limit Wiring.base toll
  by_cases he : k = r
  · subst k
    have hx : v ∈ fiber r := mem_fiber.mpr hv
    simp [hx]
    linarith
  simp only [ite_eq_right he,Nat.cast_add,Nat.cast_one]
  split <;> linarith

def InnerEarns (d : Record) (X : Wiring C.packing G) (w : Solution) (v : Fin n)
    (l : Coupling.Law (List Bool)) (k : C.Piece) (z : ℝ) :=
  Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
    (station (graphInput G,d) w (name d C k)) z

theorem InnerEarns.mono {z z' : ℝ} (h : InnerEarns d X w v l k z) (he : z ≤ z') :
    InnerEarns d X w v l k z' := by
  obtain ⟨q,hq,ht⟩ := h
  exact ⟨q,hq,ht.trans he⟩

end Poly.Layout.Physical
