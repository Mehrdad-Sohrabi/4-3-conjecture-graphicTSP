import Poly.RelayDirect
import Poly.RedRunDual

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

def redRows (a : Job × Solution) := (redDualScript a.1 a.2).1.2

theorem redRows_time : ComputableInPolyTime redRows EWJob ER := redDualScript_time.fst'.snd'

theorem local_ring (hr : RingDual X k P) (hs : ∀ i ∈ fiber k, Q i = P i) : RingDual X k Q := by
  rcases hr with ⟨ha,hg⟩|⟨ha,T,hg,hi⟩|⟨ha,hb,hi⟩
  · exact .inl ⟨ha,fun i h => by rw [hs i h]; exact hg i h⟩
  · exact .inr (.inl ⟨ha,T,hg,fun i h => (hs i h).trans (hi i h)⟩)
  exact .inr (.inr ⟨ha,hb,fun i h => (hs i h).trans (hi i h)⟩)

theorem noncircle (ha : Mandate.Remaining X r k) (hn : ¬C.Ordinary k) : ¬ C.circlePart k := by
  rcases ha with ⟨_,_,hc,_⟩|⟨_,h,_⟩|⟨_,_,_,⟨_,hc⟩|hc⟩
  · exact hc.2.1
  · exact (hn h).elim
  · exact hc.2.1
  exact (no_hard_circle hc).elim

end Poly.Layout.Physical.Remote
