import Poly.AllPlans
import Poly.SectorStart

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

namespace All

open Gap.Assembly Poly.Weave.Wide.Patched
variable {h : Recorded d C} {hw : Written d C X w} {U D E : List ℕ} {z : ℝ}
  {Z R : Finset (Fin n)} {x y : ↥Z} {i j : X.Wire} {s : Sheet} {W : List Sheet}


theorem request_equal {V J : Type} {a b : J → V} {H : MGraph} {d' : Outer.Encoding a b H}
    {T : Outer.Table} {M N : V → Finset J} (h₁ : Outer.Requests d' T M)
    (h₂ : Outer.Requests d' T N) : M = N := by
  have sub {M N : V → Finset J} (h₁ : Outer.Requests d' T M) (h₂ : Outer.Requests d' T N)
      (v : V) : M v ⊆ N v := by
    intro e he
    obtain ⟨j,hj,heq⟩ := (h₂.mem v _).mp ((h₁.mem v _).mpr ⟨e,he,rfl⟩)
    exact (d'.idx.injective (Fin.ext heq)) ▸ hj
  exact funext fun v => Subset.antisymm (sub h₁ h₂ v) (sub h₂ h₁ v)

theorem plan_local (ha : Plans h hw r k P) (he : ∀ i ∈ fiber k, Q i = P i) :
    Plans h hw r k Q := by
  let D := All.pickList d C w r k
  let M := Outer.Pruned.restrict (encoding h hw) D
  have hx (i) (hi : i ∈ fiber k) : M Q i = M P i := by
    unfold M Outer.Pruned.restrict
    rw [he i hi]
  rcases ha with ⟨hpages,h₁,u,hu,A,B,F,hf,hd,ho,hb,hcost,hg,hx'⟩|
    ⟨hD,hkr,s,hs,Z,x,y,i,j,hL,F,A,B,hW,ht⟩
  · refine .inl ⟨hpages,?_,u,hu,A,B,F,hf,hd,ho,?_,?_,hg,hx'⟩
    · intro i hi
      rw [show Outer.Pruned.restrict (encoding h hw) D Q i = _ from hx i hi]
      exact h₁ i hi
    · intro i hi
      rw [show Outer.Pruned.restrict (encoding h hw) D Q i = _ from hx i hi]
      exact hb i hi

    have hb' : Mandate.bill (fiber k) A (M Q) = Mandate.bill (fiber k) A (M P) :=
      sum_congr rfl (fun i hi => congrArg _ (hx i hi))
    exact (congrArg (fun a : ℕ => 2 * (a : ℝ)) hb').trans_le hcost
  have hy := he y.val (hL.sub y.property)
  refine .inr ⟨hD,hkr,s,hs,Z,x,y,i,j,hL,F,A,B,?_,
    ⟨ht.enter,ht.leave,ht.route,hy.trans ht.pair,by rw [hy,ht.size]⟩⟩
  refine ⟨hW.flip,hW.rank,hW.nonempty,fun i hi => ?_,?_⟩
  · rw [he i hi]
    exact hW.best i hi
  have hb' : Mandate.bill (fiber k) A Q = Mandate.bill (fiber k) A P :=
    sum_congr rfl (fun i hi => congrArg _ (he i hi))
  rw [hb']
  exact hW.price

end All

end Poly.Layout.Physical.Remote
