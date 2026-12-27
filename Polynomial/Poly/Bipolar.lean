import Poly.LayoutComponents

/-! # Bipolar numbering with two specified endpoints
Grow the numbered prefix from s. Among neighbors outside the prefix,
take the first vertex other than t whose deletion leaves every
remaining vertex reachable from t. The default is t itself.
-/
namespace Poly.Bipolar
open Poly.Layout Trim GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev Task := (Rows × ℕ × ℕ) × List ℕ
abbrev EB := encPair ER (encPair encUnary encUnary)
abbrev ED := encPair EB EL

def rest (p : Task) (l : List ℕ) := p.2.filter fun i => !(l.contains i)
def afterV (p : Task) (l : List ℕ) (i : ℕ) := (rest p l).filter fun j => j != i
def side (p : Task) (l : List ℕ) (i : ℕ) := component p.1.1 (afterV p l i) p.1.2.2
def options (p : Task) (l : List ℕ) :=
  (rest p l).filter fun i => i != p.1.2.2 &&
    (l.any fun j => (row p.1.1 i).contains j) &&
    ((afterV p l i).all fun j => (side p l i).contains j)

def advance (p : Task) (l : List ℕ) (_ : ℕ) :=
  p.2.filter fun i => l.contains i || i == (options p l).headD p.1.2.2

def start (p : Task) := p.2.filter fun i => i == p.1.2.1

def past (p : Task) (k : ℕ) := (List.range k).foldl (advance p) (start p)
def rank (p : Task) (i : ℕ) :=
  ((List.range (p.2.length + 1)).filter fun k => (past p k).contains i).headD 0

def number (p : Task) := p.2.map fun i => (i,rank p i)

variable {α : Type} {e : α ↪ List Bool} {p : α → Task}
    {s : α → List ℕ} {x : α → ℕ}

@[fun_prop] theorem rest_time (hp : ComputableInPolyTime p e ED)
    (hs : ComputableInPolyTime s e EL) :
    ComputableInPolyTime (fun t => rest (p t) (s t)) e EL := by
  unfold rest
  fun_prop

@[fun_prop] theorem after_time (hp : ComputableInPolyTime p e ED)
    (hs : ComputableInPolyTime s e EL) (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => afterV (p t) (s t) (x t)) e EL := by
  unfold afterV
  fun_prop

@[fun_prop] theorem side_time (hp : ComputableInPolyTime p e ED)
    (hs : ComputableInPolyTime s e EL) (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => side (p t) (s t) (x t)) e EL := by
  unfold side
  fun_prop

theorem advance_time : ComputableInPolyTime
    (fun t : (Task × List ℕ) × ℕ => advance t.1.1 t.1.2 t.2)
    (encPair (encPair ED EL) encUnary) EL := by
  unfold advance options ED EB ER EL
  fun_prop

theorem scan_time : ComputableInPolyTime (fun x : Task × List ℕ =>
    x.2.foldl (advance x.1) (start x.1)) (encPair ED EL) EL := by
  have hh : ComputableInPolyTime start ED EL := by unfold start ED EB ER EL; polytime
  refine foldl_bounded (step:=advance) (fst ED EL) (snd _ _) (hh.comp (fst _ _)) advance_time
    (fun x _ s => s.Sublist x.1.2) (fun _ => List.filter_sublist)
    (fun _ _ _ _ _ _ => List.filter_sublist) 1 1 ?_
  intro x l s _ h
  have h₁ := Prune.length_encList_le_of_sublist encUnary h
  have h₂ := length_le_encPair_right EB EL x.1
  have h₃ := length_le_encPair_left ED EL x
  simp only [pow_one,one_mul]
  exact h₁.trans (h₂.trans (h₃.trans (Nat.le_succ _)))

@[fun_prop] theorem past_time (hp : ComputableInPolyTime p e ED)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => past (p t) (x t)) e EL :=
  scan_time.comp (g:=fun t => (p t,List.range (x t))) (hp.prod (range.comp hx))

@[fun_prop] theorem rank_time (hp : ComputableInPolyTime p e ED)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => rank (p t) (x t)) e encUnary := by
  unfold rank
  fun_prop

theorem number_time : ComputableInPolyTime number ED (encList (encPair encUnary encUnary)) := by
  unfold number
  fun_prop

end Poly.Bipolar
