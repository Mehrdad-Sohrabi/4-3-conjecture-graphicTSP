import Poly.ArcRunStrict
/-! # The solid packing cycle paired with a menu row on the host graph -/
namespace Poly.ArcRun
open Poly.Trim Gap Gap.Circle Gap.Ear Gap.Contraction Finset
open Poly.Layout Poly.Layout.Physical
open scoped Classical
variable {n t : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {k : C.Piece}
  {A : Rows} {p a : Fin (fiber k).card} {x y : ↥(fiber k)} {X : Wiring C.packing G}

theorem menu_table (e : Fin t ≃ ↥(fiber k)) (hA : Codes A ((inside k).comap e))
    (ord : C.Ordinary k) (W : Wheel G k)
    (ha : p ≠ a) (hc : Circle.Close p a ∨ W.chord p a) :
    ∃ B ∈ menu A, Unlock.Table e (Wheel.localGraph G k) (W.atPos p) (W.atPos a)
      (Mandate.solid A,B) := by
  obtain ⟨B,hB,ho,hh⟩ := menu_open e hA ord W ha hc
  obtain ⟨hs,hl⟩ := Mandate.closed_rim ord
  have hr := Mandate.solid_read e hA
  refine ⟨B,hB,?_,ho,?_⟩
  · change Tour _ (Unlock.back e (Mandate.solid A))
    rw [hr]
    exact ⟨hs.symm,fun i j hn => hs.supp i j (fun he => hn (C.packing_host he)),hs.even,hs.conn⟩
  change Gap.length (Unlock.back e (Mandate.solid A)) + 2 * Gap.length (Unlock.back e B) + 6 ≤ _
  rw [hr,hl,Fintype.card_coe]
  linarith

theorem center_table (e : Fin t ≃ ↥(fiber k)) (hA : Codes A ((inside k).comap e))
    (hp : CenterPair X k x y) :
    ∃ B ∈ menu A, Unlock.Table e (Wheel.localGraph G k) x y (Mandate.solid A,B) := by
  obtain ⟨ht,_,_,ord,p,a,hx,hy,hc⟩ := hp
  have hne : p ≠ a := fun h => ht.1
    (hx.symm.trans ((congrArg (C.ordinary_wheel ord).atPos h).trans hy))
  rw [← hx,← hy]
  exact menu_table e hA ord _ hne hc

end Poly.ArcRun
