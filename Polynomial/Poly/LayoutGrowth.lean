import Poly.LayoutStage

/-! # Deterministic growth with a prescribed forest

Add one vertex at a time. A crossing forest edge always has priority.
The prefix is stored as a filtered copy of the original names. Recover
the parent of each vertex by replaying its first successful step.
-/
namespace Poly.Layout.Growth
open Trim GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev Data := (Rows × Rows × ℕ) × List ℕ
abbrev EB := encPair ER (encPair ER encUnary)
abbrev ED := encPair EB EL

def earlier (A : Rows) (s : List ℕ) (i : ℕ) :=
  s.filter fun j => (row A i).contains j

def candidates (p : Data) (s : List ℕ) (A : Rows) :=
  p.2.filter fun i => !(s.contains i) && !(earlier A s i).isEmpty

def options (p : Data) (s : List ℕ) :=
  candidates p s p.1.2.1 ++ candidates p s p.1.1

def advance (p : Data) (s : List ℕ) (_ : ℕ) :=
  p.2.filter fun i => s.contains i || i == (options p s).headD p.1.2.2

def start (p : Data) := p.2.filter fun i => i == p.1.2.2

def past (p : Data) (k : ℕ) := (List.range k).foldl (advance p) (start p)

def rank (p : Data) (i : ℕ) :=
  ((List.range (p.2.length + 1)).filter fun k => (past p k).contains i).headD 0

def parent (p : Data) (i : ℕ) :=
  let s := past p (rank p i - 1)
  if i == p.1.2.2 then i else (earlier p.1.2.1 s i ++ earlier p.1.1 s i).headD i

def grow (p : Data) := p.2.map fun i => (i,parent p i,rank p i)

variable {α : Type} {e : α ↪ List Bool} {a : α → Rows} {p : α → Data}
    {s : α → List ℕ} {x : α → ℕ}

@[fun_prop] theorem earlier_time (ha : ComputableInPolyTime a e ER)
    (hs : ComputableInPolyTime s e EL) (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => earlier (a t) (s t) (x t)) e EL := by
  unfold earlier EL
  fun_prop

theorem advance_time : ComputableInPolyTime
    (fun t : (Data × List ℕ) × ℕ => advance t.1.1 t.1.2 t.2)
    (encPair (encPair ED EL) encUnary) EL := by
  unfold advance options candidates ED EB ER EL
  fun_prop

theorem scan_time : ComputableInPolyTime (fun x : Data × List ℕ =>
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

@[fun_prop] theorem parent_time (hp : ComputableInPolyTime p e ED)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => parent (p t) (x t)) e encUnary := by
  unfold parent
  dsimp only
  fun_prop

theorem grow_time : ComputableInPolyTime grow ED (encList (encPair encUnary EP)) := by
  unfold grow EP
  fun_prop

end Poly.Layout.Growth
