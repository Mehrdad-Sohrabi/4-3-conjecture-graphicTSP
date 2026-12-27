import Poly.LayoutCutVote

/-! # Computing every leaf, interior and port duty on the pruned trunk

A port is represented by a child, with an equivalence relation on
siblings. Distinct children with the same port may propose duplicate
tests. These do not influence coverage or deletion. -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime

def kids (w : Wood) (u : ℕ) :=
  w.2.2.filter fun v => v != u && childOf w v == u

def basic (w : Wood) (u : ℕ) : Cut :=
  (w.2.2.filter fun v => below w u v && (v != u || (kids w u).isEmpty),
   w.2.2.filter fun v => !(below w u v))

def belongs (w : Wood) (a : Rows) (v j : ℕ) :=
  (kids w (childOf w v)).any fun z => (row a v).contains z && below w z j

def shores (w : Wood) (a : Rows) (v : ℕ) : Cut :=
  (w.2.2.filter (belongs w a v),
   w.2.2.filter fun j => j != childOf w v && !(belongs w a v j))

def admit (w : Wood) (a : Rows) (d v : ℕ) :=
  !(belongs w a v d) && !((shores w a v).2.isEmpty)

def cuts (w : Wood) (a : Rows) (d : ℕ) : List Cut :=
  let l := avoid w.2.2 w.1
  l.map (basic w) ++ (l.filter (admit w a d)).map (shores w a)

def directed (w : Wood) (a : Rows) (d : ℕ) (l : Table) :=
  elect (l,cuts w a d)

variable {α : Type} {e : α ↪ List Bool} {w : α → Wood} {a : α → Rows}
  {d v j : α → ℕ} {l : α → Table}

@[fun_prop] theorem kids_time (hw : ComputableInPolyTime w e EW)
    (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun x => kids (w x) (v x)) e EL := by
  unfold kids EL
  fun_prop

@[fun_prop] theorem basic_time (hw : ComputableInPolyTime w e EW)
    (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun x => basic (w x) (v x)) e EC := by
  unfold basic EC EL
  fun_prop

@[fun_prop] theorem belongs_time (hw : ComputableInPolyTime w e EW)
    (ha : ComputableInPolyTime a e ER)
    (hv : ComputableInPolyTime v e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => belongs (w x) (a x) (v x) (j x)) e encBool := by
  unfold belongs
  fun_prop

@[fun_prop] theorem shores_time (hw : ComputableInPolyTime w e EW)
    (ha : ComputableInPolyTime a e ER) (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun x => shores (w x) (a x) (v x)) e EC := by
  unfold shores EC EL
  fun_prop

@[fun_prop] theorem admit_time (hw : ComputableInPolyTime w e EW)
    (ha : ComputableInPolyTime a e ER) (hd : ComputableInPolyTime d e encUnary)
    (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun x => admit (w x) (a x) (d x) (v x)) e encBool := by
  unfold admit
  fun_prop

@[fun_prop] theorem cuts_time (hw : ComputableInPolyTime w e EW)
    (ha : ComputableInPolyTime a e ER) (hd : ComputableInPolyTime d e encUnary) :
    ComputableInPolyTime (fun x => cuts (w x) (a x) (d x)) e (encList EC) := by
  unfold cuts
  dsimp only
  fun_prop

@[fun_prop] theorem directed_time (hw : ComputableInPolyTime w e EW)
    (ha : ComputableInPolyTime a e ER) (hd : ComputableInPolyTime d e encUnary)
    (hl : ComputableInPolyTime l e ET) :
    ComputableInPolyTime (fun x => directed (w x) (a x) (d x) (l x)) e Ballot.EO :=
  elect_time.comp (hl.prod (cuts_time hw ha hd))

end Poly.Layout.Mark
