import Poly.SectorSheet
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

open Gap.Assembly Poly.Weave.Wide.Patched
variable {h : Recorded d C} {hw : Written d C X w} {U D E : List ℕ} {z : ℝ}
  {Z R : Finset (Fin n)} {x y : ↥Z} {i j : X.Wire} {s : Sheet} {W : List Sheet}


variable {F : Fin n → ℕ} {A B : X.Wire → Fin n}

set_option maxHeartbeats 500000 in
theorem earned_leaf (hz : Scoped h hw P l k)
    (ho : Downward X)
    (hs : LeafSheetSpec h hw k Z x y i j s)
    (ha : LeafWork X r k F P A B)
    (ht : LeafPass Z x.val y.val i j P A B) :
    Mandate.Won G X.a X.b (fiber k) ∅ X.level (weight l) ((encoding h hw).row l)
      (Hybrid.state l) [s] (limit r k) := by
  have h₀ := hz.accounts
  have hl : SiteLaw X.a X.b (fiber k) (weight l) ((encoding h hw).row l) :=
    ⟨h₀.pos,h₀.prob,h₀.even,fun e he => h₀.marginal e (.inl he)⟩
  have hu : Equipped P (fiber k) (weight l) ((encoding h hw).row l) :=
    ⟨fun i u _ => hz.hits i u,fun u _ => hz.frequencies u⟩
  have hA := Mandate.start (R:=∅) X.physical (ho k) ha.flip ha.rank
    (fun v hv _ => ha.nonempty v hv) ha.best hl hu
  have hp := Mandate.leaf_passage hA hs.sub y.property ht
  have hi : i ∈ Accounts.crosses X.a X.b (fiber k) Z := by rw [hs.cut];simp
  have hwin := win_from_sheet hs hA hp h₀.even (by
    intro t v
    unfold Accounts.marks
    rw [Accounts.inner_flip ha.flip]) (hl.marginal i (mem_filter.mp hi).2.1)
  refine hA.settle_list (.inr (.inl ⟨_,rfl⟩)) ?_ ?_
  · intro u hm
    rw [List.mem_singleton] at hm
    exact hm.symm ▸ hwin
  simpa using ha.price

end Poly.Layout.Physical.Remote
