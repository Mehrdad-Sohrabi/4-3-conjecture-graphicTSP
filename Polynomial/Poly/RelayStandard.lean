import Poly.RelayPanel
import Poly.RelayDirect
import Poly.RedRunRows
import Poly.ArcHostCenter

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

def Fits (f : Desk → Station) : Prop :=
  ∀ a, (f a).1.1 = room a.1.1 a.2 ∧ (f a).2.1 = firstExit a.1.1 a.1.2 a.2 ∧
    tables (redStation a.1.1 a.1.2 a.2) ⊆ tables (f a)

def Collect (f : Desk → Station) (d : Record) (X : Wiring C.packing G) (w : Solution) (v : Fin n)
    (l : Coupling.Law (List Bool)) (k : C.Piece) (z : ℝ) :=
  Earns G (fiber k) v X.level (Hybrid.rowAt G d w v l) (weight l)
    (panel f (((graphInput G,d),w),name d C k)) z

theorem include_red {z : ℝ} (h : Recorded d C) (hf : Fits f)
    (he : RedEarns d X w v l k z) : Collect f d X w v l k z := by
  let t : Desk := (((graphInput G,d),w),name d C k)
  exact ArcHost.lift h (hf t).1 (Earns.enlarge he (hf t).1.symm (hf t).2.1.symm (hf t).2.2)

theorem usual (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (hl : Leaves d C w r k) (ha : Mandate.Remaining X r k)
    (hb : EarPay.Balanced X ({r} : Finset C.Piece)ᶜ)
    (hf : Fits f) (hn : name d C k ∉ targets (job d C r) w) (ho : C.Ordinary k) :
    Collect f d X w v l k (invoice X r k) := by
  by_cases hh : InnerEarns d X w v l k (invoice X r k)
  · exact include_red h hf hh.red
  obtain ⟨hk,_,he,_,ht⟩ := (ArmPay.classified h hw hm hv hz hi hl ha hb hh).2.resolve_right
    (fun hn => hn.1 ho)
  rcases ht with h₁|⟨⟨e,b,heq,hp⟩,_⟩
  · exact (hn ((targets_iff h hw (down hm.1 hm.2.1) hm.1).mpr
      ⟨hl,Cover.Installed.closed_circle X ho,h₁.2.1⟩)).elim
  obtain ⟨x,y,hp'⟩ := center_pair h hw hm hk hl ho e b heq hp
  let t : Desk := (((graphInput G,d),w),name d C k)
  obtain ⟨m,hm',hc⟩ := ArcHost.center_rows (v:=v) h hw hm hk hz hi hp' (hf t).2.1
  refine ⟨m,hm',hc.trans ?_⟩
  rw [invoice,adjustment,ite_eq_left (And.intro hk ho),he,limit,ite_eq_right hk]
  linarith [Nat.cast_nonneg (α:=ℝ) (C.allowance k)]

end Poly.Layout.Physical.Remote
