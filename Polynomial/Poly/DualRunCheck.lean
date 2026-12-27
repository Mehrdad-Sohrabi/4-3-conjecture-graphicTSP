import Poly.DualRunTicket
import Poly.PruneBridgeStrong
import Poly.UnlockStable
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


open Poly.Coupling.Source (addEdge)

def roomRows (N : ℕ) (H : MGraph) := Layout.rows N (H.edges.map fun z => (z,z))

def central (R : Rows) (l : List ℕ) (i j : ℕ) :=
  let U := avoid (avoid l i) j
  (U.any fun k => (row R i).contains k) && (U.any fun k => (row R j).contains k) &&
    U.all fun x => U.all fun y => (component R U x).contains y

def twoPins (N : ℕ) (H : MGraph) (T : Rows) :=
  H.verts.any fun i => H.verts.any fun j =>
    i != j && !(row T i).isEmpty && !(row T j).isEmpty &&
    central (roomRows N H) H.verts i j &&
    pruneStrong (addEdge (addEdge H i j) i j)

def regionCheck (j : Job) (w : Solution) (i : ℕ) (s : Trio) :=
  twoPins (order j.1.2) (cut3 (room j.1 i) s) (dropTable j w)

variable {α : Type} {e : α ↪ List Bool} {J : α → Job} {W : α → Solution}
    {I : α → ℕ} {s : α → Trio}

@[fun_prop] theorem roomRows_time {H : α → MGraph} (hi : ComputableInPolyTime I e encUnary)
    (hh : ComputableInPolyTime H e encMGraph) :
    ComputableInPolyTime (fun x => roomRows (I x) (H x)) e ER := by
  unfold roomRows
  apply Layout.rows_time hi
  unfold ET EP
  fun_prop

@[fun_prop] theorem central_time {R : α → Rows} {S : α → List ℕ} {K : α → ℕ}
    (hr : ComputableInPolyTime R e ER) (hs : ComputableInPolyTime S e EL)
    (hi : ComputableInPolyTime I e encUnary) (hk : ComputableInPolyTime K e encUnary) :
    ComputableInPolyTime (fun x => central (R x) (S x) (I x) (K x)) e encBool := by
  unfold central
  fun_prop

@[fun_prop] theorem plus_time {H : α → MGraph} {K : α → ℕ}
    (hh : ComputableInPolyTime H e encMGraph) (hi : ComputableInPolyTime I e encUnary)
    (hk : ComputableInPolyTime K e encUnary) :
    ComputableInPolyTime (fun x => addEdge (H x) (I x) (K x)) e encMGraph := by
  unfold addEdge
  polytime

theorem twoPins_time {H : α → MGraph} {T : α → Rows} (hi : ComputableInPolyTime I e encUnary)
    (hh : ComputableInPolyTime H e encMGraph) (ht : ComputableInPolyTime T e ER) :
    ComputableInPolyTime (fun x => twoPins (I x) (H x) (T x)) e encBool := by
  unfold twoPins
  fun_prop

theorem regionCheck_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime I e encUnary)
    (hs : ComputableInPolyTime s e ETrio) :
    ComputableInPolyTime (fun a => regionCheck (J a) (W a) (I a) (s a)) e encBool := by
  have hg := Physical.graph_time.comp (hj.fst'.prod hw.fst')
  have hr := room_time.comp (hj.fst'.prod hi)
  exact twoPins_time (order_time.comp hj.fst'.snd') (pruneCut_time hr hs)
    (ramps_time hg (ranks_time hj.fst'.snd' hw))

end Poly.Layout.Physical.Remote
