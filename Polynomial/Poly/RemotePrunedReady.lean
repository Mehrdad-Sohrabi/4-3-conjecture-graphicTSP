import Poly.RemotePrunedLaw
import Poly.RemotePrunedMachine
import Poly.RemotePrunedScope
import Poly.PruneJointResult

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Weave.Hybrid Poly.Coupling.Stack Poly.Coupling.Stack.Bits

variable {p : Coupling.Law (List Bool)} {f : List Bool → List Bool}
    {h : Recorded d C} {hw : Written d C X w} {ho : Downward X} {hL : Oriented h hw r S L}

variable {D : List ℕ} {Q : Rows}

open Poly.Outer.Pruned

theorem pruned_ready (ho : Downward X) (hL : Oriented h hw r S L)
    (hq : Outer.Requests (encoding h hw) T P)
    (hp : ∀ v, P v ⊆ inc X.a X.b v)
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → L (C.owner (X.a e)) = none)
    (ha : ∀ v, ∀ e ∈ req L P v, ((encoding h hw).idx e).val ∉ D)
    (hs : Bundle (Outer.Pruned.restrict (encoding h hw) D (req L P))
      (fun e => Batch.source L e.val) (fun e => X.b e.val))
    (hb : noBridge (fun e : Live (encoding h hw) D => Batch.source L e.val)
      (fun e => X.b e.val)) :
    Spec (encoding h hw) D (recovered L P) (prunedLaw (job d C r) w S D T) := by
  have he := requests ho hL hq
  have hv : SameEdges (fun e : Live (encoding h hw) D => Batch.source L e.val)
      (fun e => X.b e.val) (fun e => left L e.val) (fun e => right L e.val) :=
    fun e => same L e.val
  have hl (e : Live (code ho hL) D) : left L e.val ≠ right L e.val := by
    have hn := (Batch.valid L).loopless e.val
    rcases same L e.val with ⟨hi,hj⟩|⟨hi,hj⟩ <;> rw [hi,hj]
    · exact hn
    exact hn.symm
  exact recover_pruned he hp hd
    (Outer.Pruned.correct (D:=D) he ha hl (hv.bundled hs) (hv.robust hb))

end Poly.Layout.Physical.Remote
