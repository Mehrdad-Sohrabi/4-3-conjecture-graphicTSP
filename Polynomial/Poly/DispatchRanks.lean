import Poly.DispatchSize

/-! # Explicit ranks and edge labels from a history

A finished vertex receives no subsequent increment. Unreached vertices
share the same increment, strictly above every retiring vertex's local
increment. Ties in the local order are retained exactly. -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def localRank (ans : Answer) (v : ℕ) := ans.2.2.1.getD v 0
def inc (s : List ℕ) (ans : Answer) (v : ℕ) :=
  if s.contains v then
    if ans.1.contains v then localRank ans v + 1 else ans.2.2.1.sum + 2
  else 0

def clock (f : Method) (j : Job) (bs : Bank) (v : ℕ) :=
  (bs.map fun k => inc k.1 (play f j k) v).sum

def keys (f : Method) (j : Job) (bs : Bank) :=
  bs.flatMap fun k => (play f j k).2.1

abbrev Solution := List Pair × List ℕ
abbrev ESol := encPair EE EL

def wiring (f : Method) (j : Job) : Solution :=
  let bs := replay f j
  (keys f j bs,(List.range (order j.1.2)).map (clock f j bs))

variable {f : Method} {α : Type} {e : α ↪ List Bool} {j : α → Job} {b : α → Bank}
    {v : α → ℕ}

theorem inc_time :
    ComputableInPolyTime (fun x : (List ℕ × Answer) × ℕ => inc x.1.1 x.1.2 x.2)
      (encPair (encPair EL EAns) encUnary) encUnary := by
  unfold inc localRank EAns EE EP EL
  polytime

theorem clock_time (hf : ComputableInPolyTime f EIS EAns)
    (hj : ComputableInPolyTime j e EJob) (hb : ComputableInPolyTime b e EBank)
    (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun u => clock f (j u) (b u) (v u)) e encUnary := by
  have h := fst e EChange
  have hp := play_time hf (hj.comp h) (snd e EChange)
  have hi := inc_time.comp (((snd e EChange).fst'.prod hp).prod (hv.comp h))
  have hs : ComputableInPolyTime (fun z : List ℕ => z.sum) EL encUnary := by unfold EL;polytime
  exact hs.comp (mapWithInput (f:=fun u (k : Patch) => inc k.1 (play f (j u) k) (v u)) hb hi)

theorem wiring_time (hf : ComputableInPolyTime f EIS EAns) :
    ComputableInPolyTime (wiring f) EJob ESol := by
  have hb := replay_time hf
  have hk := play_time hf (fst EJob EChange) (snd EJob EChange)
  have hr := range.comp (order_time.comp (fst EI encUnary).snd')
  have hw := clock_time hf (fst EJob encUnary) (hb.comp (fst _ _)) (snd _ _)
  exact (flatMapWithInput (f:=fun j k => (play f j k).2.1) hb hk.snd'.fst').prod
    (mapWithInput (f:=fun j v => clock f j (replay f j) v) hr hw)

theorem wiring_machine (hf : ComputableInPolyTime f EIS EAns) :
    RunsInPolyTime EJob ESol (wiring f) :=
  runsInPolyTime_of_computableInPolyTime (wiring_time hf)

theorem rank_le (a : Answer) (i : ℕ) : localRank a i ≤ a.2.2.1.sum := by
  unfold localRank
  generalize a.2.2.1 = l
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp [List.getD_eq_getElem?_getD] at *
      exact (ih j).trans (Nat.le_add_left _ _)

end Poly.Layout.Dispatch
