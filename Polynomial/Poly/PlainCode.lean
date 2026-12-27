import Poly.PlainChord
import Poly.PlainLucky

/-! # Turn and reservation tests on the actual physical labels -/
namespace Poly.Plain
open Poly.Layout Poly.Pathway Trim GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
abbrev Work := Layout.Input × Frame
abbrev EW := encPair Layout.EI EF
abbrev Output := ℕ × Table × Table × Layout.Pair
abbrev EO := encPair encUnary (encPair Layout.ET (encPair Layout.ET Layout.EP))

def pin (d : Record) (q : ℕ) (z : Layout.Pair) :=
  if leader d z.1 + 2 = q then z.1 else z.2

def port (d : Record) (q : ℕ) (z : Layout.Pair) :=
  (pin d q z,if plain d (q-2) then z else (0,0))

def apartPt (d : Record) (j : Job) (z : Layout.Pair) :=
  port d j.1 z != port d j.1 j.2.1.1 && port d j.1 z != port d j.1 j.2.2.1

def spares (u : Work) (j : Job) :=
  (exterior u.1).filter fun z =>
    ((leader u.1.2 z.1 + 2 == j.1 || leader u.1.2 z.2 + 2 == j.1) &&
      !(active u.1.2 u.2.1 u.2.2.1 z)) && apartPt u.1.2 j z

def separate (d : Record) (j : Job) :=
  port d j.1 j.2.1.1 != port d j.1 j.2.2.1

def instant (u : Work) (j : Job) :=
  let d := u.1.2
  !(ordinary d (j.1-2)) ||
    !(balanced (hostRows u.1.1) (row (fibers d) (j.1-2))
      (pin d j.1 j.2.1.1) (pin d j.1 j.2.2.1))

def single (u : Work) := (jobs (search u.2)).filter fun j =>
  separate u.1.2 j && (instant u j || !(spares u j).isEmpty)

def reserve (u : Work) (j : Job) :=
  if instant u j then (0,0) else (spares u j).headD (0,0)

def twins (u : Work) := (jobs (search u.2)).filter fun j =>
  decide (2 ≤ Pathway.other j.1 j.2.1) || decide (2 ≤ Pathway.other j.1 j.2.2)

def distinct (u : Work) := (jobs (search u.2)).filter (separate u.1.2)

def thirds (u : Work) (j : Job) :=
  (nearby (search u.2) j.1).filter fun z => apartPt u.1.2 j z.1

def asCourse (u : Work) (j : Job) (r : Layout.Pair) : Output :=
  let arms := traceBoth (search u.2) j
  (j.1,arms.1,arms.2,r)

def asSpokes (u : Work) (j : Job) : Output :=
  (j.1,[j.2.1,j.2.2,(thirds u j).headD default],[],(0,0))

def choose (u : Work) :=
  if !(single u).isEmpty then
    let j := (single u).headD default
    asCourse u j (reserve u j)
  else if !(twins u).isEmpty then
    asCourse u ((twins u).headD default) (0,0)
  else asSpokes u ((distinct u).headD default)

def perform (p : Dispatch.InputS) := choose (p.2.1,Dispatch.stage p.1 p.2)

variable {α : Type} {e : α ↪ List Bool} {d : α → Record} {q : α → ℕ}
    {z : α → Layout.Pair} {u : α → Work} {j : α → Job}

@[fun_prop] theorem pin_time (hd : ComputableInPolyTime d e ERecord)
    (hq : ComputableInPolyTime q e encUnary) (hz : ComputableInPolyTime z e Layout.EP) :
    ComputableInPolyTime (fun x => pin (d x) (q x) (z x)) e encUnary := by
  unfold pin
  fun_prop

@[fun_prop] theorem port_time (hd : ComputableInPolyTime d e ERecord)
    (hq : ComputableInPolyTime q e encUnary) (hz : ComputableInPolyTime z e Layout.EP) :
    ComputableInPolyTime (fun x => port (d x) (q x) (z x)) e (encPair encUnary Layout.EP) := by
  unfold port
  fun_prop

@[fun_prop] theorem apart_time (hd : ComputableInPolyTime d e ERecord)
    (hj : ComputableInPolyTime j e EJ) (hz : ComputableInPolyTime z e Layout.EP) :
    ComputableInPolyTime (fun x => apartPt (d x) (j x) (z x)) e encBool := by
  unfold apartPt
  fun_prop

@[fun_prop] theorem separate_time (hd : ComputableInPolyTime d e ERecord)
    (hj : ComputableInPolyTime j e EJ) :
    ComputableInPolyTime (fun x => separate (d x) (j x)) e encBool := by
  unfold separate
  fun_prop

end Poly.Plain
