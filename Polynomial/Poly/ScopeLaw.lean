import Poly.RelayConclusion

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

open Gap.Labelled

structure Trace (X : Wiring C.packing G) (k : C.Piece) {I : Type} [Fintype I]
    (p : I → ℝ) (B : I → X.Wire → Bool) : Prop where
  pos : ∀ i, 0 ≤ p i
  prob : ∑ i, p i = 1
  even : ∀ i v, Even ((Labelled.inc X.a X.b v).filter fun e => B i e).card
  marginal : ∀ (e : X.Wire), (X.a e ∈ fiber k ∨ X.b e ∈ fiber k ∨
    C.owner (X.a e) ≠ C.owner (X.b e)) → (∑ i, if B i e then p i else 0) = 2/3
  retained : ∀ i : I, ∀ v, (Labelled.inc X.a X.b v).card = 3 →
    ∀ U ⊆ Labelled.inc X.a X.b v, U ⊆ X.outs k → 2 ≤ U.card → ∃ e ∈ U, B i e = true

theorem Trace.link {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}
    (hz : Trace X k p B) (e : ↥X.labels) :
    (∑ i, if B i (.inr e) then p i else 0) = 2/3 := hz.marginal _ (.inr (.inr (X.unequal e)))

structure Scoped (h : Recorded d C) (hw : Written d C X w) (P : Fin n → Finset X.Wire)
    (l : Coupling.Law (List Bool)) (k : C.Piece) : Prop where
  valid : Coupling.Valid l
  accounts : Trace X k (weight l) ((encoding h hw).row l)
  hits : ∀ i v, (P v).card = 2 → ∃ e ∈ P v, (encoding h hw).row l i e = true
  frequencies : ∀ v, (P v).Nonempty →
    (∑ i, if flag (P v) ((encoding h hw).row l i) then weight l i else 0) = 2 / 3

end Poly.Layout.Physical.Remote
