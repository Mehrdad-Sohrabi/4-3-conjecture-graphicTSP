import Poly.SectorEarn
import Poly.SectorLeafEarn
import Poly.AllLocalPlans
import Poly.AllSelectCore
import Poly.RemotePrunedScope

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


set_option maxHeartbeats 600000 in
theorem wins (hm : Normal X r)
    (hz : Outer.Pruned.Spec (encoding h hw) (allDrops d C w r) Q l)
    (hav : ∀ i, ∀ e ∈ Q i, ((encoding h hw).idx e).val ∉ allDrops d C w r)
    (hk : Selected d C w r k) (ha : Plans h hw r k Q) :
    ∃ u ∈ fiber k, Mandate.Won G X.a X.b (fiber k) (if k = r then {u} else ∅) X.level
      (weight l) ((encoding h hw).row l) (Hybrid.state l)
      (patches (job d C r) w (name d C k)) (limit r k) := by
  rcases ha with ⟨hp,ht⟩|⟨hd,hkr,s,he,Z,x,y,i,j,hs,F,A,B,hW,hL⟩
  · exact earned_draft hz (All.from_list h hw hk) (fun e hi => All.from_all h hw hk e (.inl hi))
      (fun i e he hn => hav i e he (All.from_list h hw hk e hn)) hm hp ht
  have hsc : Scoped h hw Q l k := by
    refine pruned_scoped hz (All.drop_inside h hw r) ?_
    intro e he' hown
    have hu := All.from_all h hw hk e (.inl (mem_fiber.mpr hown)) he'
    rw [hd] at hu
    exact List.not_mem_nil hu
  refine ⟨x.val,hs.sub x.property,?_⟩
  rw [he,ite_eq_right hkr]
  exact earned_leaf hsc (down hm.1 hm.2.1) hs hW hL

end All

end Poly.Layout.Physical.Remote
