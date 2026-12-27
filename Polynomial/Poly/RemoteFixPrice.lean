import Poly.RemoteRunLaw

/-! # Charging a switched member directly from saturation of its two exits

The restored law need not have any prescribed frequency on internal
gates of a pivot. Saturation replaces the reserve in the circuit bound. -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

open Poly.Kernel Gap.Labelled Gap.Circle.Stem
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

variable {h : Recorded d C} {hw : Written d C X w}

variable {ho : Downward X} {hL : Oriented h hw r S L} {p : Coupling.Law (List Bool)}
    {Q : Rows} {l : X.Pivot k}

open Gap.Assembly Poly.Outer.Direct Poly.Weave.Hybrid

theorem direct_price {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}
    {U : List ℕ} {c : ℝ} (hs : name d C k ∈ U) (ho : X.Down k)
    (l : X.Pivot k) (hn : 4 ≤ (fiber k).card) (hz : Accounts.Law X.a X.b p B)
    (hh : ∀ i, ∃ e ∈ X.outs k, B i e = true) (hc : Wiring.base k ≤ c) :
    DirectPrice X v d U k p B c := by
  have hsize : (X.J k).card = (fiber k).card :=
    internal_count (fun e => (X.physical e).ne) l.two
  obtain ⟨W,hW,hpar,hcost⟩ := circuit_bits (J:=X.J k) (by rw [hsize];exact hn)
    p B hz.pos hz.prob (fun e _ => hz.marginal e)
  let r : X.Wire → Bool := fun _ => false
  have hx (i : I) (_ : Disjoint (fiber k) ∅) : ∃ e ∈ X.outs k, 0 < Labelled.copies r (B i) e := by
    obtain ⟨e,he,he'⟩ := hh i
    exact ⟨_,he,by simp [Labelled.copies,he']⟩
  refine ⟨∅,empty_subset _,fun i => matrix X.a X.b (cycleCount X.a X.b (fiber k) (W i) r (B i)),
    fun i => Wiring.toggle_local (X:=X) (k:=k) (r:=r) ho (hW i) l.two (hx i),
    fun i => (family_on hs).reflects (C:=B i) (W:=W i) (fun e => (X.physical e).ne) r (hpar i),?_⟩
  rw [cycle_price (hz.restrict (fiber k)) W r]
  rw [hsize] at hcost
  have he : (∑ e ∈ X.outs k, price r e) = 4 := by norm_num [price,r,l.size]
  rw [he]
  unfold Wiring.base at hc
  linarith

end Poly.Layout.Physical.Remote
