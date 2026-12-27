import Poly.RedManyMenu
import Poly.CutTime
import Poly.CutRecover

/-! Try each triple of edge positions, with a sentinel for no deletion.
A candidate must remain connected even after any further single deletion. -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}


def pruneStrong (H : MGraph) :=
  (List.range (H.edges.length + 1)).all fun i =>
    H.verts.all fun x => H.verts.all fun y => (H.reachSel (Cut.after H [i]) [x]).contains y

variable {α : Type} {e : α ↪ List Bool} {H : α → MGraph} {t s : α → Trio}

@[fun_prop] theorem pruneStrong_time (hh : ComputableInPolyTime H e encMGraph) :
    ComputableInPolyTime (fun a => pruneStrong (H a)) e encBool := by
  unfold pruneStrong Cut.after Cut.ids
  polytime

@[fun_prop] theorem pruneCut_time (hh : ComputableInPolyTime H e encMGraph)
    (hs : ComputableInPolyTime s e ETrio) :
    ComputableInPolyTime (fun a => cut3 (H a) (s a)) e encMGraph :=
  cut3_time.comp (hh.prod hs)

end Poly.Layout.Physical.Remote
