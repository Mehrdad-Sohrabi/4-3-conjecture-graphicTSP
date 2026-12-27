import Poly.DispatchPrice
import Poly.PlainAnswer

/-! # Reading the ranks of an unmarked ear from its two edge lists

A common endpoint of successive links gives the internal vertex.
The last target of each arm is encoded by zero. No orientation or
chosen witness for the ear is needed as additional input. -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def shared (a b : Pair) :=
  if a.1 = b.1 ∨ a.1 = b.2 then a.1 else a.2

def nextName (l : List Pair) (i : ℕ) :=
  if i+1 < l.length then shared (l.getD i (0,0)) (l.getD (i+1) (0,0)) else 0

def track (l : List Pair) := (List.range l.length).map (nextName l)
def pathNames (l : Table) := track (l.reverse.map Prod.snd)

def earRank (w : Plain.Output) (i : ℕ) :=
  Ear.rank w.1 (pathNames w.2.1) (pathNames w.2.2.1) (i+2)

def sites (w : Plain.Output) :=
  if w.2.2.1.isEmpty then [w.1-2] else
  ((w.1 :: (pathNames w.2.1 ++ pathNames w.2.2.1)).filter (fun x => 2 ≤ x)).map (· - 2)

def emit (d : Record) (w : Plain.Output) : Answer :=
  (sites w, (w.2.1 ++ w.2.2.1).map Prod.fst,
    (List.range (order d)).map (earRank w),w.2.2.2)

variable {α : Type} {e : α ↪ List Bool} {l : α → Table} {w : α → Plain.Output}
  {i : α → ℕ} {u : α → List Pair} {d : α → Record}

@[fun_prop] theorem track_time (hu : ComputableInPolyTime u e EE) :
    ComputableInPolyTime (fun x => track (u x)) e EL := by
  unfold track nextName shared EL
  unfold EE EP at hu
  polytime

@[fun_prop] theorem names_time (hl : ComputableInPolyTime l e ET) :
    ComputableInPolyTime (fun x => pathNames (l x)) e EL := by
  unfold pathNames
  apply track_time
  unfold ET EP at hl
  unfold EE EP
  polytime

@[fun_prop] theorem earRank_time (hw : ComputableInPolyTime w e Plain.EO)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => earRank (w x) (i x)) e encUnary := by
  have h1 := names_time hw.snd'.fst'
  have h2 := names_time hw.snd'.snd'.fst'
  have hq := hw.fst'
  unfold EL at h1 h2
  unfold earRank Ear.rank Ear.remaining
  polytime

@[fun_prop] theorem sites_time (hw : ComputableInPolyTime w e Plain.EO) :
    ComputableInPolyTime (fun x => sites (w x)) e EL := by
  have h1 := names_time hw.snd'.fst'
  have h2 := names_time hw.snd'.snd'.fst'
  have hq := hw.fst'
  have he := hw.snd'.snd'.fst'
  unfold ET EP at he
  unfold EL at h1 h2
  unfold sites EL
  polytime

theorem emit_time (hd : ComputableInPolyTime d e ERecord)
    (hw : ComputableInPolyTime w e Plain.EO) :
    ComputableInPolyTime (fun x => emit (d x) (w x)) e EAns := by
  have hl : ComputableInPolyTime
      (fun x => ((w x).2.1 ++ (w x).2.2.1).map Prod.fst) e EE := by
    have h1 := hw.snd'.fst'
    have h2 := hw.snd'.snd'.fst'
    unfold ET EP at h1 h2
    unfold EE EP
    polytime
  have hm := mapWithInput (f:=fun x i => earRank (w x) i) (range.comp (order' hd))
    (earRank_time (hw.comp (fst _ _)) (snd _ _))
  exact (sites_time hw).prod (hl.prod (hm.prod hw.snd'.snd'.snd'))

end Poly.Layout.Dispatch
