import Poly.CenterRunResult

/-! # Recovering a local cycle from an ordered incident edge

The machine tries every ordered pair of labels. It never needs a supplied
cycle or a list of cyclic positions. -/
namespace Poly.ArcRun
open Poly.Trim GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

abbrev D := ℕ × ℕ
abbrev ED := encPair encUnary encUnary
abbrev EStart := encPair ER ED

def nexts (A : Rows) (s : D) :=
  (List.range A.length).filter fun j => (row A s.2).contains j && j != s.1

def forward (A : Rows) (s : D) : D := (s.2,(nexts A s).headD 0)

def move (x : (Rows × D) × ℕ) := (forward x.1.1)^[x.2] x.1.2

def walk (A : Rows) (a b : ℕ) :=
  (List.range A.length).map fun i => (move ((A,a,b),i)).2

theorem forward_time :
    ComputableInPolyTime (fun x : Rows × D => forward x.1 x.2) EStart ED := by
  unfold forward nexts EStart ED ER EL
  polytime

lemma move_bound (A : Rows) (a b : ℕ) (i : ℕ) :
    let t := (forward A)^[i] (a,b)
    t.1 ≤ A.length + a + b ∧ t.2 ≤ A.length + a + b := by
  induction i with
  | zero => simp; omega
  | succ i ih =>
    let u := (forward A)^[i] (a,b)
    rw [Function.iterate_succ_apply']
    refine ⟨ih.2,?_⟩
    change (nexts A u).headD 0 ≤ _
    cases hh : nexts A u with
    | nil => exact Nat.zero_le _
    | cons j l =>
      have hm : j ∈ nexts A u := hh.symm ▸ List.mem_cons_self
      have hj := List.mem_range.mp (List.mem_filter.mp hm).1
      exact le_trans hj.le (by omega)

theorem move_time :
    ComputableInPolyTime move (encPair EStart encUnary) ED := by
  have hb : ComputableInPolyTime (fun x : (Rows × D) × ℕ =>
      3 * (x.1.1.length + x.1.2.1 + x.1.2.2) + 1) (encPair EStart encUnary) encUnary := by
    unfold EStart ED ER EL
    polytime
  refine iterateWith (step:=forward) (par:=fun x : (Rows × D) × ℕ => x.1.1)
    (fst EStart encUnary).fst' (snd _ _) (fst EStart encUnary).snd'
    forward_time hb.polyBounded ?_
  intro x k _
  have hh := move_bound x.1.1 x.1.2.1 x.1.2.2 k
  simp only [ED,length_encPair,length_encUnary]
  change ((forward x.1.1)^[k] x.1.2).1 ≤ _ ∧ ((forward x.1.1)^[k] x.1.2).2 ≤ _ at hh
  omega

theorem walk_trial_time :
    ComputableInPolyTime (fun x : Rows × D => walk x.1 x.2.1 x.2.2) EStart EL := by
  apply mapWithInput (f:=fun x : Rows × D => fun i => (move (x,i)).2)
  · unfold EStart ED ER EL
    polytime
  exact move_time.snd'

@[fun_prop] theorem walk_time {α : Type} {E : α ↪ List Bool} {A : α → Rows} {a b : α → ℕ}
    (h : ComputableInPolyTime A E ER) (ha : ComputableInPolyTime a E encUnary)
    (hb : ComputableInPolyTime b E encUnary) :
    ComputableInPolyTime (fun x => walk (A x) (a x) (b x)) E EL :=
  walk_trial_time.comp (h.prod (ha.prod hb))

end Poly.ArcRun
