import Poly.WeaveActualTop

/-! # Paying the hard circle case with no incoming wires

This includes the two separated exits and the protected triple.
All terminal identities, activity conditions, the detected marginal,
and the required reservation follow from the layout and the circle.
-/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Poly.Weave Poly.Kernel Poly.Weave.Hybrid Gap.Labelled
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}
    {v : Fin n} {a b : ↥(fiber k)}

theorem hard_circle_pair (hm : Normal X r) (hk : k ≠ r) (ho : X.OnlyOut k)
    (hc : Mandate.HardCircle X k) : PairDue X r k := by
  obtain ⟨hc,hr,⟨hz,hs⟩,hf,hn⟩ := hc
  rw [hf] at hn
  refine ring_due hm hk ho hr hz hn ?_ ?_
  · rcases hs with ht|⟨ht,_⟩
    · exact .inr (Mandate.hold_triple (hm.2.2.2.1 k) ht)
    exact .inl ht.le
  intro a b _
  exact .inl (.inl ((member_degree k a).trans (hc.1 a.val a.property)))

theorem hard_circle_income (h : Recorded d C) (hw : Written d C X w)
    (hm : Normal X r) (hg : TwoConnected G) (hv : C.owner v = r)
    (hl : Leaves d C w r k) (hk : k ≠ r) (ho : X.OnlyOut k)
    (hc : Mandate.HardCircle X k) : Remainder d X r w v k (limit r k) :=
  paid_pair h hw hm hg hv hl (hard_circle_pair hm hk ho hc)

def PairFamily (C : Cover G) (d : Record) :=
  ∃ r : C.Piece,
  let w := layout (job d C r)
  ∀ X : Wiring C.packing G, Written d C X w → Normal X r →
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ →
    ∀ k, Leaves d C w r k → Mandate.Remaining X r k →
      PairDue X r k ∨ (k ≠ r ∧ X.OnlyOut k ∧ Mandate.HardCircle X k)

theorem PairFamily.funded (h : Recorded d C) (hg : TwoConnected G)
    (hs : PairFamily C d) : Funded C d := by
  obtain ⟨r,hs⟩ := hs
  refine ⟨r,?_⟩
  intro w X hw hm hb hx v hv
  apply pair_funding h hw hm hg hv
  intro k hl
  rcases hs X hw hm hb k hl (hx k hl) with hh|⟨hk,ho,hc⟩
  · exact hh
  exact hard_circle_pair hm hk ho hc

end Poly.Layout.Physical
