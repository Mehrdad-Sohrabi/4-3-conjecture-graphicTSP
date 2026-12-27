import Poly.PieceRoute
import Poly.LayoutComponents
import Poly.ProgramLaw

/-! # Testing and splicing independently generated physical witnesses

An exterior contribution from `u` to `v` contributes to the degree at
`v` of two local bills, those of the owners of `u` and `v`. This gives a
boundary test independent of internal flags or the private law. For each
member we filter its proposed matrices with this test and a graph search,
and take one of minimum total entry sum. A single shared exterior row
thus costs a sum of searches, even if the product of sizes of the lists
of private alternatives would be exponential.

All tests apply to the top-left n by n block, padding with zero, just as
in `tourMatrix`. The last operation reads actual physical parities after
addition, including repeated copies of the same edge.
-/

namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev Border := List (ℕ × ℕ)
abbrev EBorder := encList (encPair encUnary encUnary)
abbrev Offer := List ℕ × List Rows
abbrev EOffer := encPair EL encTables
abbrev Common := ℕ × List ℕ × Border
abbrev ECommon := encPair encUnary (encPair EL EBorder)
abbrev Row := Common × List Offer
abbrev ERow := encPair ECommon (encList EOffer)
abbrev Context := Rows × Common
abbrev EC := encPair ER ECommon
abbrev Test := Context × List ℕ
abbrev ET := encPair EC EL

def due (d : Border) (s : List ℕ) (i : ℕ) :=
  (d.filter fun e => e.2 == i && s.contains e.1 != s.contains e.2).length

def degree (n : ℕ) (t : Rows) (i : ℕ) :=
  ((List.range n).map (matrixEntry t i)).sum

def score (n : ℕ) (t : Rows) := ((List.range n).map (degree n t)).sum

def values (A t : Rows) (i j : ℕ) : Bool :=
  matrixEntry t i j == matrixEntry t j i &&
    (matrixEntry t i j == 0 || (row A i).contains j)

def support (n : ℕ) (t : Rows) :=
  (List.range n).map fun i => (List.range n).filter fun j => 0 < matrixEntry t i j

def endAt (p : Common) (B : Rows) (i : ℕ) : Bool :=
  i == p.1 || (row B i).any fun j => decide (p.2.1.getD j 0 < p.2.1.getD i 0)

def escape (p : Common) (B : Rows) (s : List ℕ) :=
  s.all fun i => (component B s i).any (endAt p B)

def valid (p : Test) (t : Rows) :=
  let A := p.1.1
  let n := A.length
  (List.range n).all (fun i =>
    ((List.range n).all (values A t i)) &&
    decide ((degree n t i + due p.1.2.2.2 p.2 i) % 2 = 0)) &&
  escape p.1.2 (support n t) p.2

def best (p : Context) (h : Offer) :=
  (argminBy (score p.1.length) (h.2.filter (valid (p,h.1)))).getD []

def combine (p : Context) (ts : List Offer) :=
  Block.Pieces.add p.1.length (ts.map (best p))

def extract (g : MGraph) (t : Rows) :=
  g.edges.map fun e => decide (matrixEntry t e.1 e.2 % 2 = 1)

def emit (x : GraphInput) (r : Row) :=
  extract (mgraphOfInput x) (combine (hostRows x,r.1) r.2)

variable {α : Type} {e : α ↪ List Bool} {s : α → List ℕ} {n i : α → ℕ} {t : α → Rows}

@[fun_prop] theorem due_time {d : α → Border}
    (hd : ComputableInPolyTime d e EBorder)
    (hs : ComputableInPolyTime s e EL) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => due (d x) (s x) (i x)) e encUnary := by
  unfold EBorder at hd
  unfold EL at hs
  unfold due
  polytime

@[fun_prop] theorem degree_time (hn : ComputableInPolyTime n e encUnary)
    (ht : ComputableInPolyTime t e ER) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => degree (n x) (t x) (i x)) e encUnary := by
  unfold ER EL at ht
  unfold degree matrixEntry
  polytime

theorem score_time (hn : ComputableInPolyTime n e encUnary) (ht : ComputableInPolyTime t e ER) :
    ComputableInPolyTime (fun x => score (n x) (t x)) e encUnary :=
  GraphicTSP.Matching.sum' (mapWithInput (f:=fun x => degree (n x) (t x))
    (range.comp hn) (degree_time (hn.comp (fst _ _)) (ht.comp (fst _ _)) (snd _ _)))

@[fun_prop] theorem support_time (hn : ComputableInPolyTime n e encUnary)
    (ht : ComputableInPolyTime t e ER) :
    ComputableInPolyTime (fun x => support (n x) (t x)) e ER := by
  unfold ER EL at ht ⊢
  unfold support matrixEntry
  polytime

end Poly.Weave
