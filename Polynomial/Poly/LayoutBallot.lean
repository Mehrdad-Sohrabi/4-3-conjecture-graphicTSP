import Poly.LayoutLabels

/-! # Polynomial selection and orientation of a minimal link cover

For each requirement the two lists give the labels that cover it in
the forward or reverse orientation. Delete expendable labels one by
one, then use the first exclusive requirement to orient each survivor.
-/
namespace Poly.Layout.Ballot
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

abbrev Rule := List Pair × List Pair
abbrev Roster := List Rule × List Pair
abbrev ERu := encPair EE EE
abbrev ES := encPair (encList ERu) EE
abbrev EO := encList (encPair EP encBool)

def covers (r : Rule) (i : Pair) := r.1.contains i || r.2.contains i
def erase (s : List Pair) (i : Pair) := s.filter fun j => j != i
def meets (r : List Rule) (s : List Pair) := r.all fun a => s.any (covers a)
def take (p : Roster) (s : List Pair) (i : Pair) :=
  if meets p.1 (erase s i) then erase s i else s
def winners (p : Roster) := p.2.foldl (take p) p.2
def critical (p : Roster) (i : Pair) :=
  p.1.filter fun r => !((erase (winners p) i).any (covers r))
def forwards (p : Roster) (i : Pair) :=
  ((critical p i).headD ([],[])).1.contains i
def vote (p : Roster) := (winners p).map fun i => (i,forwards p i)

variable {α : Type} {e : α ↪ List Bool} {r : α → Rule}
    {s : α → List Pair} {i : α → Pair} {p : α → Roster}

@[fun_prop] theorem covers_time (hr : ComputableInPolyTime r e ERu)
    (hi : ComputableInPolyTime i e EP) :
    ComputableInPolyTime (fun t => covers (r t) (i t)) e encBool := by
  unfold covers
  fun_prop

@[fun_prop] theorem erase_time (hs : ComputableInPolyTime s e EE)
    (hi : ComputableInPolyTime i e EP) :
    ComputableInPolyTime (fun t => erase (s t) (i t)) e EE := by
  unfold erase EE
  fun_prop

theorem step_time : ComputableInPolyTime
    (fun t : (Roster × List Pair) × Pair => take t.1.1 t.1.2 t.2)
    (encPair (encPair ES EE) EP) EE := by
  unfold take meets ES ERu EE
  fun_prop

theorem shrink (p : Roster) (s : List Pair) (i : Pair) : (take p s i).Sublist s := by
  unfold take
  split
  · exact List.filter_sublist
  exact List.Sublist.refl _

theorem winners_time : ComputableInPolyTime winners ES EE := by
  refine foldl_bounded (step:=take) id' (snd _ _) (snd _ _) step_time
    (fun x _ s => s.Sublist x.2) (fun x => List.Sublist.refl _)
    (fun x _ _ _ _ h => (shrink x _ _).trans h) 1 1 ?_
  intro x l s _ h
  have h₁ := Prune.length_encList_le_of_sublist EP h
  have h₂ := length_le_encPair_right (encList ERu) EE x
  simp only [pow_one,one_mul]
  exact h₁.trans (h₂.trans (Nat.le_succ _))

@[fun_prop] theorem winners' (hp : ComputableInPolyTime p e ES) :
    ComputableInPolyTime (fun t => winners (p t)) e EE := winners_time.comp hp

@[fun_prop] theorem critical_time (hp : ComputableInPolyTime p e ES)
    (hi : ComputableInPolyTime i e EP) :
    ComputableInPolyTime (fun t => critical (p t) (i t)) e (encList ERu) := by
  unfold critical
  fun_prop

@[fun_prop] theorem forwards_time (hp : ComputableInPolyTime p e ES)
    (hi : ComputableInPolyTime i e EP) :
    ComputableInPolyTime (fun t => forwards (p t) (i t)) e encBool := by
  unfold forwards
  fun_prop

theorem vote_time : ComputableInPolyTime vote ES EO := by
  refine mapWithInput winners_time ((snd _ _).prod ?_)
  exact forwards_time (fst _ _) (snd _ _)

theorem machine : RunsInPolyTime ES EO vote := runsInPolyTime_of_computableInPolyTime vote_time

end Poly.Layout.Ballot
