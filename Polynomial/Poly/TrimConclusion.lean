import Poly.TrimSettle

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

open Poly.Block Poly.Block.Matrix Poly.Residual

def TrimBudget (C : Cover G) (d : Record) (r : C.Piece) :=
  ∀ (X : Wiring C.packing G) (w : Solution), Written d C X w → Normal X r →
    ∀ k, Leaves d C w r k → Mandate.Remaining X r k → ¬ C.Ordinary k →
      3 ≤ (activeVertices X k).card → CanPrune canTrim d C w r k

theorem trim_block (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hs : TrimBudget C d r) :
    Bounds C (trimTests redCoreStation (graphInput G,d)) := by
  obtain ⟨X,hw,hr,he,ha,hl,hb,hp,hx⟩ := Mandate.outcome h hg hn r
  obtain ⟨Y,hy,_,_,_,_,hyb⟩ := layout_arm_allocation h hg hn r
  have heqXY := written_unique hw hy
  subst Y
  have ho := down hr he
  have hm : Normal X r := ⟨hr,he,ha,hl,fun k hk => hb.1 k (by simp [hk])⟩
  obtain ⟨P,hq,ht⟩ := local_plan h hw r
  have heq : @Finset.univ C.Piece SetLike.instFintype = (univ : Finset C.Piece) := by ext; simp
  have hu : EarPay.Balanced X ({r} : Finset C.Piece)ᶜ := by
    simp only [Finset.compl_eq_univ_sdiff,heq] at hyb ⊢
    exact hyb
  exact trim_settle h hw hm hu hx hg ht hq (ht.safe ho hp) (hs X _ hw hm) rfl


def trimTour :=
  tour (Matrix.select (both 0 (trimTests redCoreStation)))

def TerminalOrders : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, Gap.TwoConnected G → 4 ≤ n →
    ∀ C : Cover G, ∀ d, Recorded d C → ∃ r, TrimBudget C d r

theorem trim_solution (hs : TerminalOrders) : Poly.Solves trimTour := by
  apply Residual.reduction (trimTests_time redCoreStation_time)
  intro n G hg hn _ C d hd
  obtain ⟨r,hr⟩ := hs hg hn C d hd
  exact trim_block hd hg (by simp; omega) hr

end Poly.Layout.Physical.Remote
