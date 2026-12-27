import Poly.AllWins
import Poly.AllApprove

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


theorem each_price (hm : Normal X r) (hz : Approved h hw r P Q l)
    (hk : Selected d C w r k) (hp : Plans h hw r k Q) :
    ∃ u ∈ fiber k, ∀ v : Fin n, (k = r → v = u) →
      Wide.Patched.DirectPrice (patches (job d C r) w (name d C k)) X v d
        (flipList (job d C r) w) k (weight l) (Hybrid.state l) ((encoding h hw).row l)
        (invoice X r k) := by
  have ho := down hm.1 hm.2.1
  have hc := ((pruneEligible_iff h hw).mp hk).2.1
  have hn : ¬C.Ordinary k := fun ha => hc (Cover.Installed.closed_circle X ha)
  have hu : name d C k ∉ flipList (job d C r) w := by
    simp only [flipList,List.mem_append]
    rintro ((h₁|h₁)|h₁)
    · exact hc ((switch_iff h hw (ho k)).mp h₁).1
    · exact hc ((arms_iff h hw (ho k)).mp h₁).1
    exact All.not_pivot h hw hm hk h₁
  obtain ⟨u,hu',hw'⟩ := wins hm hz.spec hz.avoids hk hp
  refine ⟨u,hu',fun v hv => ?_⟩
  simp only [invoice,adjustment,hn,and_false,ite_false,add_zero]
  refine lift_won hu ?_ hw'
  split
  · rename_i ht
    rw [hv ht]
  exact empty_subset _

end All

end Poly.Layout.Physical.Remote
