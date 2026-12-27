import Poly.MarkStock
import Poly.MarkPermit

/-! # Deterministic scan of all orientations

Each orientation is inspected once. The set of eligible extensions
decreases as the table grows. The state of the fold is always a
sublist of the original list of orientations.
-/
namespace Poly.Layout.Mark
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o r i j x : C.Piece} {s t : List ℕ} {f : Frame} {q : Result}

variable {W J : Type} [Fintype W] [Fintype J] {P : Dispatch.PlanFor hint d C o r q.1}
  {Y : Ear.Layer.Frame P W J} {e : Edge C.packing G}

open Gap.Ear.Sprout
variable {K D U A : Finset C.Piece} {F B : Finset (Edge C.packing G)}
    {g k : C.Piece → ℕ} {l m : Table} {y : C.Piece}


abbrev Work := (Record × Result) × Table
abbrev EWork := encPair (encPair ERecord EX) ET

def initial (p : Work) := clip p.2 (startTable p.1.1 p.1.2)

def install (p : Work) (l : Table) (z : Link) :=
  if eligible p.1.1 p.1.2 l z then
    clip p.2 (l ++ z :: trace p.1.1 p.1.2 l z.2.1 z.2.2)
  else l

def scan (p : Work) := p.2.foldl (install p) (initial p)

def enlarged (p : Input) (q : Result) := scan ((p.2,q),stock p)

theorem initial_time : ComputableInPolyTime initial EWork ET := by
  have h : ComputableInPolyTime (fun p : Work => p) EWork EWork := id'
  exact clip_time h.snd' (base_time h.fst'.fst' h.fst'.snd')

theorem install_time : ComputableInPolyTime
    (fun p : (Work × Table) × Link => install p.1.1 p.1.2 p.2)
    (encPair (encPair EWork ET) (encPair EP EP)) ET := by
  unfold install EWork ET
  fun_prop

theorem scan_time : ComputableInPolyTime scan EWork ET := by
  refine foldl_bounded (step:=install) id' (snd _ _) initial_time install_time
    (fun x _ s => s.Sublist x.2) (fun x => List.filter_sublist) ?_ 1 1 ?_
  · intro x _ _ _ _ h
    unfold install
    split
    · exact List.filter_sublist
    exact h
  intro x l s _ h
  have h₁ := Prune.length_encList_le_of_sublist (encPair EP EP) h
  have h₂ := length_le_encPair_right (encPair ERecord EX) ET x
  simp only [pow_one,one_mul]
  exact h₁.trans (h₂.trans (Nat.le_succ _))

@[fun_prop] theorem enlarged_time {α : Type} {E : α ↪ List Bool} {p : α → Input} {b : α → Result}
    (hp : ComputableInPolyTime p E EI) (hq : ComputableInPolyTime b E EX) :
    ComputableInPolyTime (fun t => enlarged (p t) (b t)) E ET :=
  scan_time.comp ((hp.snd'.prod hq).prod (stock_time hp))

theorem enlarged_machine : RunsInPolyTime (encPair EI EX) ET
    (fun p : Input × Result => enlarged p.1 p.2) :=
  runsInPolyTime_of_computableInPolyTime (enlarged_time (fst _ _) (snd _ _))

end Poly.Layout.Mark
