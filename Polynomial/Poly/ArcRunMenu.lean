import Poly.ArcRunTrace
/-! # Explicit open rows for a cycle with an optional chord

After tracing, the two ports have positions zero and k. An arc row
doubles the initial interval except for the edge at x. The two chord
rows use x,y as the chord endpoints and choose opposite intervals. -/
namespace Poly.ArcRun
open Poly.Trim GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

abbrev Plan := D × D
abbrev EP := encPair ED ED

def jump (n i : ℕ) := if i+1 = n then 0 else i+1

def loads (p : Plan) (i : ℕ) : ℕ :=
  let x := p.1.1
  let k := p.1.2
  let y := p.2.1
  let r := p.2.2
  let pick := decide (i < x) || (decide (k ≤ i) && decide (i < y))
  if r = 0 then
    if i < k then if i = x then 0 else 2 else 1
  else if r = 1 then
    if pick then if i+1 == x || i+1 == y then 0 else 2 else 1
  else
    if pick then 1 else if i == x || i == y then 0 else 2

def addChord (p : Plan) (i j : ℕ) : ℕ :=
  if p.2.2 = 0 then 0 else
    (if j = p.2.1 then if i = p.1.1 then 1 else 0 else 0) +
    (if j = p.1.1 then if i = p.2.1 then 1 else 0 else 0)

def entry (p : Plan) (n i j : ℕ) :=
  (if j = jump n i then loads p i else 0) +
  (if i = jump n j then loads p j else 0) + addChord p i j

def draw (l : List ℕ) (p : Plan) : Rows :=
  Unlock.fill l.length fun i j => entry p l.length (l.idxOf i) (l.idxOf j)

def batch (r : Rows × D) :=
  (Unlock.guesses r.1).map fun p => draw (walk r.1 r.2.1 r.2.2) p

def menu (A : Rows) := (Unlock.pairs A).flatMap fun t => batch (A,t)

theorem loads_time :
    ComputableInPolyTime (fun z : Plan × ℕ => loads z.1 z.2)
      (encPair EP encUnary) encUnary := by
  unfold loads EP ED
  dsimp only
  fun_prop

@[fun_prop] theorem loads_comp {α : Type} {E : α ↪ List Bool} {p : α → Plan} {i : α → ℕ}
    (hp : ComputableInPolyTime p E EP) (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun z => loads (p z) (i z)) E encUnary :=
  loads_time.comp (hp.prod hi)

theorem entry_time :
    ComputableInPolyTime (fun z : Plan × ℕ × D => entry z.1 z.2.1 z.2.2.1 z.2.2.2)
      (encPair EP (encPair encUnary ED)) encUnary := by
  unfold entry addChord jump EP ED
  fun_prop

theorem draw_time :
    ComputableInPolyTime (fun x : List ℕ × Plan => draw x.1 x.2)
      (encPair EL EP) ER := by
  unfold draw
  apply Unlock.fill_time
  · unfold EL
    fun_prop
  have hs : ComputableInPolyTime (fun z : ((List ℕ × Plan) × ℕ) × ℕ => 
      (z.1.1.2,z.1.1.1.length,z.1.1.1.idxOf z.1.2,z.1.1.1.idxOf z.2))
      (encPair (encPair (encPair EL EP) encUnary) encUnary) (encPair EP (encPair encUnary ED)) := by
    unfold EP ED EL
    polytime
  exact entry_time.comp hs

theorem batch_time : ComputableInPolyTime batch EStart (encList ER) :=
  mapWithInput (f:=fun r : Rows × D => draw (walk r.1 r.2.1 r.2.2))
    (Unlock.guesses_time.comp (fst ER ED))
    (draw_time.comp ((walk_trial_time.comp (fst EStart EP)).prod (snd EStart EP)))

theorem menu_time : ComputableInPolyTime menu ER (encList ER) :=
  flatMapWithInput (f:=fun A t => batch (A,t)) Unlock.pairs_time batch_time

end Poly.ArcRun
