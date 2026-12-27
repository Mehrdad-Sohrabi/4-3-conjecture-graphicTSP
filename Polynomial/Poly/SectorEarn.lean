import Poly.SectorLift
import Poly.SectorQuiet
import Poly.SheetOfferPages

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

open Gap.Assembly Poly.Weave.Wide.Patched
variable {h : Recorded d C} {hw : Written d C X w} {U D E : List ℕ} {z : ℝ}
  {Z R : Finset (Fin n)} {x y : ↥Z} {i j : X.Wire} {s : Sheet} {W : List Sheet}


set_option maxHeartbeats 800000 in
theorem earned_draft (hz : Outer.Pruned.Spec (encoding h hw) E P l)
    (hsu : ∀ e, ((encoding h hw).idx e).val ∈ D → ((encoding h hw).idx e).val ∈ E)
    (heq : ∀ e, X.a e ∈ fiber k → ((encoding h hw).idx e).val ∈ E → ((encoding h hw).idx e).val ∈ D)
    (hav : ∀ i, ∀ e ∈ P i, ((encoding h hw).idx e).val ∉ D)
    (hm : Normal X r) (hp : Remote.Offer.Pages (job d C r) w (name d C k) D W)
    (ha : Mandate.Draft G (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val)
        (fiber k) X.level (decide (k = r)) (limit r k + 2 * W.length)
        (Outer.Pruned.restrict (encoding h hw) D P)) :
    ∃ u ∈ fiber k, Mandate.Won G X.a X.b (fiber k) (if k = r then {u} else ∅) X.level
      (weight l) ((encoding h hw).row l) (Hybrid.state l) W (limit r k) := by
  obtain ⟨_,u,hu,A,B,F,hf,hd,he,hb,hc,hg,ho⟩ := ha
  refine ⟨u,hu,?_⟩
  rw [show (if k = r then {u} else ∅ : Finset (Fin n)) =
      (if decide (k = r) then {u} else ∅) from by simp]
  refine live_won hz hsu heq hav ?_
  intro a b C' hs hh
  have ha := Mandate.start hg ho hf hd he hb hs hh
  refine ha.settle_list hp.1 ?_ hc
  intro s hmem
  exact live_quiet hz hsu heq hm ha (hp.2 s hmem).2

end Poly.Layout.Physical.Remote
