import Poly.SortedExact

/-! # Converting circuit tests to local prices -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

open Gap.Ear.Wiring

theorem gated_fee {v : Fin n} (hv : v ∈ fiber k)
    (hp : GateAt X P k) (hs : demand X r k ≤ 2 + C.allowance k) :
    Outer.Direct.fee X P k (if k = r then {v} else ∅) ≤ limit r k := by
  have hh : (demand X r k : ℝ) ≤ 2 + C.allowance k := by exact_mod_cast hs
  by_cases he : k = r
  · subst r
    have hz : ¬Disjoint (fiber k) {v} := fun h => disjoint_left.mp h hv (mem_singleton_self _)
    simp only [Outer.Direct.fee,limit,demand,base,ite_true,true_or,hz,false_and,ite_false,
      Nat.cast_add,Nat.cast_zero,Nat.cast_ofNat] at hh ⊢
    linarith
  by_cases hc : CanHold X k <;> simp [Outer.Direct.fee,limit,demand,hp.held,he,hc,base] at hh ⊢ <;> linarith

theorem low_fee {v : Fin n} (hv : v ∈ fiber k) (hd : X.Down k) (hc : C.circlePart k)
    (he : k ≠ r → X.Outlet k)
    (hp : GateAt X P k) (hs : demand X r k ≤ 2 + C.allowance k) :
    Circuit X k (if k = r then {v} else ∅) (limit r k) P := by
  have hf := gated_fee hv hp hs
  have hm (i) (hi : i ∈ fiber k) : (X.insideAt k i).card = 2 :=
    (X.inner_card k i hi).trans (hc.1 i hi)
  have hx : Disjoint (fiber k) (if k = r then {v} else ∅) → (X.outs k).Nonempty := by
    intro h
    exact card_pos.mp (he (by intro ha; rw [ite_eq_left ha] at h;exact disjoint_left.mp h hv (mem_singleton_self _))).2
  obtain ⟨_,_,_,f,h1,h2⟩ := ordinary_fee (P:=P) hd hm hc.2 hx
  exact ⟨hd,hm,hc.2,f,h1,h2.trans hf⟩

end Poly.Layout.Physical
