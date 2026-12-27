import Poly.QuietSheetSpec
import Poly.RedRunGates

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

namespace Check

def crossing (S Z : List ℕ) (e : Pair) :=
  S.contains e.1 && S.contains e.2 && (Z.contains e.1 != Z.contains e.2)

def side (Z : List ℕ) (x : ℕ) (e : Pair) :=
  (e.1 == x && !Z.contains e.2) || (e.2 == x && !Z.contains e.1)

def clear (Z D : List ℕ) (i : ℕ) (e : Pair) :=
  !(Z.contains e.1 || Z.contains e.2) || !D.contains i

def edges (H : MGraph) (S D : List ℕ) (u : Sheet) :=
  let i := u.1.2.1
  let j := u.1.2.2
  (Outer.indices H).contains i && (Outer.indices H).contains j && i != j &&
    (Outer.indices H).all fun e =>
      ((e == i || e == j) == crossing S u.1.1 (H.endsN e)) &&
      clear u.1.1 D e (H.endsN e)

def sites (H : MGraph) (S : List ℕ) (R : Rows) (u : Sheet) (x y : ℕ) :=
  x != y && u.1.1.contains x && u.1.1.contains y &&
    side u.1.1 x (H.endsN u.1.2.1) && side u.1.1 y (H.endsN u.1.2.2) &&
    H.verts.all fun i => !(u.1.1.contains i) || (S.contains i && (row R i).isEmpty)

def limits (H : MGraph) (S D : List ℕ) (R : Rows) (u : Sheet) (x y : ℕ) :=
  edges H S D u && sites H S R u x y

abbrev MatrixTest := Record → Sheet → ℕ → ℕ → Bool

def scan (f : MatrixTest) (d : Record) (H : MGraph) (S D : List ℕ) (R : Rows) (u : Sheet) :=
  H.verts.any fun x => H.verts.any fun y =>
    limits H S D R u x y && f d u x y

def checkedBy (f : MatrixTest) (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) (u : Sheet) :=
  scan f j.1.2 (graph j.1 w.1) (row (fibers j.1.2) i) D (innerGates (j.1,w)) u

end Check
end Poly.Layout.Physical.Remote
