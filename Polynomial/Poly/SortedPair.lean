import Poly.SortedHybrid
import Poly.WeaveSignals

/-! # Meeting a two-terminal price on the actual rows -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

open Poly.Weave Poly.Kernel Poly.Weave.Hybrid

variable {v : Fin n} {a b : ↥(fiber k)}

theorem strict_income (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hg : TwoConnected G) (hv : C.owner v = r)
    (lp : LocalPlan h hw r P)
    (hq : Outer.Requests (encoding h hw) (recipe (job d C r) w).1.2 P)
    (hn : a ≠ b) (ha : ∀ y ∈ fiber k, y ≠ a.val → y ≠ b.val → ¬ X.Active k y)
    (hp : Signal X P k a.val)
    (ht : Unlock.Seam.Serves (Contraction.inside k) a b) :
    Remainder d X r w v k (4 * ((fiber k).card : ℝ) - 6 + toll X P v k) := by
  have ho := down hm.1 hm.2.1
  have hz := valid_plan h hw _ hq (lp.safe ho (hm.plain_prices hg))
  have he : v ∉ fiber k → X.Outlet k := by
    intro h'
    exact hm.2.1 k (fun he => h' (mem_fiber.mpr (hv.trans he.symm)))
  exact strict_pair h hw ho he hz hn (pair_state h hw ho hz hn ha hp) ht

end Poly.Layout.Physical
