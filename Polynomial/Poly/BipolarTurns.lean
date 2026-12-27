import Poly.BipolarFinish

/-! # Prescribing an allowed turn at one inner vertex

A table lists admissible ordered pairs of incident links. Only the first
upward/downward pair in that table is used, even if the list repeats.
-/
namespace Poly.Pathway
open Poly.Layout GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev Turns := List (Link × Link)
abbrev ETurns := encList (encPair EK EK)
abbrev Request := Input × ℕ × Turns
abbrev ERequest := encPair EPath (encPair encUnary ETurns)

def other (q : ℕ) (z : Link) := if z.2.1 = q then z.2.2 else z.2.1

def fitsTurn (p : Bipolar.Task) (q : ℕ) (z : Link × Link) :=
  decide (Bipolar.rank p q < Bipolar.rank p (other q z.1)) &&
  decide (Bipolar.rank p (other q z.2) < Bipolar.rank p q)

def feasible (r : Request) := r.2.2.filter (fitsTurn r.1.1 r.2.1)
def chosen (r : Request) := (feasible r).headD default
def turn (r : Request) := extend r.1 [(chosen r).1,(chosen r).2]

theorem other_time : ComputableInPolyTime
    (fun t : ℕ × Link => other t.1 t.2) (encPair encUnary EK) encUnary := by
  unfold other EK EP
  polytime

@[fun_prop] theorem other' {α : Type} {e : α ↪ List Bool} {q : α → ℕ} {u : α → Link}
    (hq : ComputableInPolyTime q e encUnary) (hu : ComputableInPolyTime u e EK) :
    ComputableInPolyTime (fun t => other (q t) (u t)) e encUnary :=
  other_time.comp (hq.prod hu)

theorem choice_time : ComputableInPolyTime chosen ERequest (encPair EK EK) := by
  unfold chosen feasible fitsTurn
  fun_prop

theorem turn_time : ComputableInPolyTime turn ERequest ET := by
  apply extend_time.comp (g:=fun r => (r.1,[(chosen r).1,(chosen r).2]))
  have ha := choice_time.fst'
  have hb := choice_time.snd'
  fun_prop

theorem turn_machine : RunsInPolyTime ERequest ET turn :=
  runsInPolyTime_of_computableInPolyTime turn_time

end Poly.Pathway
