import Poly.MarkSelection
import Poly.BipolarResult

/-! # Choosing a least-cost ordered piece

Each possible pair of poles supplies an orientation by bipolar
numbering. Exterior edges retain their computed wiring directions.
Unless the member is the root, the chosen sink needs an outward port.
All tests and comparisons use only the tape representation. -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a b : E → Fin n}
    {G : MGraph} {v i j : Fin n} {e f : E} {U : Finset E} {s : List ℕ} {r : Rows}


def number (G : MGraph) (s : List ℕ) (z : Pair) (i : ℕ) :=
  Bipolar.rank ((adjacency G,z.2,z.1),s) i

@[fun_prop] theorem number_time {α : Type} {D : α ↪ List Bool} {p : α → MGraph}
    {s : α → List ℕ} {z : α → Pair} {i : α → ℕ}
    (hp : ComputableInPolyTime p D encMGraph) (hs : ComputableInPolyTime s D EL)
    (hz : ComputableInPolyTime z D EP) (hi : ComputableInPolyTime i D encUnary) :
    ComputableInPolyTime (fun x => number (p x) (s x) (z x) (i x)) D encUnary := by
  unfold number
  apply Bipolar.rank_time _ hi
  unfold Bipolar.ED Bipolar.EB
  fun_prop



abbrev Input := (MGraph × List ℕ) × List ℕ × Bool
abbrev EI := encPair (encPair encMGraph EL) (encPair EL encBool)

def goes (p : Input) (z : Pair) (v i : ℕ) :=
  if p.2.1.contains i then
    decide (number p.1.1 p.2.1 z i < number p.1.1 p.2.1 z v)
  else decide (p.1.2.getD i 0 < p.1.2.getD v 0)

def exitsAt (p : Input) (z : Pair) (v : ℕ) :=
  (Outer.indices p.1.1).filter fun e =>
    touches p.1.1 v e && goes p z v (away p.1.1 v e)

def amount (p : Input) (z : Pair) (v : ℕ) :=
  let u := exitsAt p z v
  u.length + if u.isEmpty || !(choose p.1.1 v u).isEmpty then 0 else 1

def total (p : Input) (z : Pair) := (p.2.1.map (amount p z)).sum

def poles (p : Input) : List Pair :=
  p.2.1.flatMap fun i => ((avoid p.2.1 i).map (fun j => (i,j))).filter fun z =>
    p.2.2 || !(exitsAt p z z.2).isEmpty

def least (p : Input) :=
  ((poles p).filter fun z => (poles p).all fun w => decide (total p z ≤ total p w)).headD (0,0)

def outgoingAt (p : Input) (v : ℕ) := exitsAt p (least p) v

section
variable {α : Type} {D : α ↪ List Bool} {p : α → Input} {v i : α → ℕ} {z : α → Pair}

@[fun_prop] theorem goes_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D EP) (hv : ComputableInPolyTime v D encUnary)
    (hi : ComputableInPolyTime i D encUnary) :
    ComputableInPolyTime (fun x => goes (p x) (z x) (v x) (i x)) D encBool := by
  unfold goes
  fun_prop

@[fun_prop] theorem exitsAt_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D EP) (hv : ComputableInPolyTime v D encUnary) :
    ComputableInPolyTime (fun x => exitsAt (p x) (z x) (v x)) D EL := by
  unfold exitsAt Outer.indices EL
  fun_prop

@[fun_prop] theorem amount_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D EP) (hv : ComputableInPolyTime v D encUnary) :
    ComputableInPolyTime (fun x => amount (p x) (z x) (v x)) D encUnary := by
  unfold amount
  dsimp only
  fun_prop

@[fun_prop] theorem total_time (hp : ComputableInPolyTime p D EI)
    (hz : ComputableInPolyTime z D EP) :
    ComputableInPolyTime (fun x => total (p x) (z x)) D encUnary := by
  unfold total
  fun_prop

@[fun_prop] theorem poles_time (hp : ComputableInPolyTime p D EI) :
    ComputableInPolyTime (fun x => poles (p x)) D EE := by
  unfold poles EE EP
  fun_prop

@[fun_prop] theorem least_time (hp : ComputableInPolyTime p D EI) :
    ComputableInPolyTime (fun x => least (p x)) D EP := by
  unfold least EP
  fun_prop

@[fun_prop] theorem outgoingAt_time (hp : ComputableInPolyTime p D EI)
    (hv : ComputableInPolyTime v D encUnary) :
    ComputableInPolyTime (fun x => outgoingAt (p x) (v x)) D EL := by
  unfold outgoingAt
  fun_prop

end

variable {p : Input} {z : Pair}

theorem least_spec (hh : z ∈ poles p) :
    least p ∈ poles p ∧ total p (least p) ≤ total p z := by
  let l := (poles p).filter fun z => (poles p).all fun w => decide (total p z ≤ total p w)
  obtain ⟨a,ha,hmin⟩ := exists_min_image (poles p).toFinset (total p) ⟨_,List.mem_toFinset.mpr hh⟩
  have hm : a ∈ l := List.mem_filter.mpr ⟨List.mem_toFinset.mp ha,List.all_eq_true.mpr
    (fun w hw => decide_eq_true (hmin w (List.mem_toFinset.mpr hw)))⟩
  have hmem : least p ∈ l := head_witness (0,0) ⟨_,hm⟩
  obtain ⟨h,h'⟩ := List.mem_filter.mp hmem
  exact ⟨h,of_decide_eq_true (List.all_eq_true.mp h' z hh)⟩

theorem in_poles :
    z ∈ poles p ↔ z.1 ∈ p.2.1 ∧ z.2 ∈ p.2.1 ∧ z.1 ≠ z.2 ∧
      (p.2.2 = true ∨ exitsAt p z z.2 ≠ []) := by
  obtain ⟨i,j⟩ := z
  simp [poles,avoid,and_assoc]; grind

end Poly.Layout.Mandate
