import Poly.TrimFloodTime
import Poly.LPSparseMatrices

/-! Converting the exact solutions into the marked representation.
The three input data are the order n, the capped optimum X, and the
half-integral penalty optimum Z. -/
namespace Poly.Trim
open Face.Raw GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Data := ℕ × Grid × Grid
abbrev Output := (Pair × List ℕ) × Rows
abbrev ED := encPair encUnary encMatrices
abbrev EO := encPair EI ER

def entry (Q : Grid) (i j : ℕ) : ℚ := (Q.getD i []).getD j 0

def score (n : ℕ) (Q : Grid) (i : ℕ) := ((List.range n).map (entry Q i)).sum

def layer (n : ℕ) (Q : Grid) (r : ℚ) : Rows :=
  (List.range n).map fun i => (List.range n).filter fun j => entry Q i j == r

def highs (n : ℕ) (Q : Grid) (A : Rows) : List ℕ :=
  (List.range n).filter fun i => decide (3 ≤ score n Q i) && !(row A i).isEmpty

def update (n : ℕ) (A : Rows) (H : List ℕ) : Grid :=
  (List.range n).map fun i => (List.range n).map fun j => bump A H i j

def addGrid (n : ℕ) (Q R : Grid) : Grid :=
  (List.range n).map fun i => (List.range n).map fun j => entry Q i j + entry R i j

def prepare (p : Data) : Input :=
  let n := p.1
  let A := layer n p.2.2 (1/2)
  let H := highs n p.2.1 A
  let D := update n A H
  let W := addGrid n p.2.2 D
  ((layer n W 1,layer n W (1/2)),(List.range n).filter fun i => score n D i == -1)

def assemble (p : Input) : Output := (p,run p.1)
def roundCover (p : Data) := assemble (prepare p)
def solve (g : GraphInput) := roundCover (numVerts g,Sparse.matrices g)

variable {A : Type} {e : A ↪ List Bool}
    {n i j : A → ℕ} {Q R : A → Grid} {r : A → ℚ} {B : A → Rows} {H : A → List ℕ}

@[fun_prop] theorem entry_time (hq : ComputableInPolyTime Q e encGrid)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => entry (Q x) (i x) (j x)) e encRat :=
  listGetDWithInput (listGetDWithInput hq hi []) hj 0

@[fun_prop] theorem score_time (hn : ComputableInPolyTime n e encUnary)
    (hq : ComputableInPolyTime Q e encGrid) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => score (n x) (Q x) (i x)) e encRat := by
  unfold score
  apply Affine.ratSum_polytime.comp
  fun_prop

@[fun_prop] theorem layer_time (hn : ComputableInPolyTime n e encUnary)
    (hq : ComputableInPolyTime Q e encGrid) (hr : ComputableInPolyTime r e encRat) :
    ComputableInPolyTime (fun x => layer (n x) (Q x) (r x)) e ER := by
  unfold layer ER EL
  fun_prop

@[fun_prop] theorem highs_time (hn : ComputableInPolyTime n e encUnary)
    (hq : ComputableInPolyTime Q e encGrid) (ha : ComputableInPolyTime B e ER) :
    ComputableInPolyTime (fun x => highs (n x) (Q x) (B x)) e EL := by
  unfold highs EL
  fun_prop

@[fun_prop] theorem update_time (hn : ComputableInPolyTime n e encUnary)
    (ha : ComputableInPolyTime B e ER) (hh : ComputableInPolyTime H e EL) :
    ComputableInPolyTime (fun x => update (n x) (B x) (H x)) e encGrid := by
  unfold update encGrid
  fun_prop

@[fun_prop] theorem addGrid_time (hn : ComputableInPolyTime n e encUnary)
    (hq : ComputableInPolyTime Q e encGrid) (hr : ComputableInPolyTime R e encGrid) :
    ComputableInPolyTime (fun x => addGrid (n x) (Q x) (R x)) e encGrid := by
  unfold addGrid encGrid
  fun_prop

theorem prepare_time : ComputableInPolyTime prepare ED EI := by
  have hn := fst encUnary encMatrices
  have hx := (snd encUnary encMatrices).fst'
  have hz := (snd encUnary encMatrices).snd'
  have ha := layer_time hn hz (const (1/2))
  have hd := update_time hn ha (highs_time hn hx ha)
  have hw := addGrid_time hn hz hd
  refine ((layer_time hn hw (const 1)).prod (layer_time hn hw (const (1/2)))).prod ?_
  unfold EL
  apply filterWithInput
  · fun_prop
  fun_prop

theorem round_time : ComputableInPolyTime roundCover ED EO :=
  (id'.prod (run_time.comp (fst EP EL))).comp prepare_time

theorem solve_time : ComputableInPolyTime solve encGraphInput EO :=
  round_time.comp (numVerts_polytime.prod Sparse.matrices_time)

theorem solve_machine : RunsInPolyTime encGraphInput EO solve :=
  runsInPolyTime_of_computableInPolyTime solve_time

end Poly.Trim
