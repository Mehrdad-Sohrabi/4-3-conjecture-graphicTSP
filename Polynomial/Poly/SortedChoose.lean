import Poly.SortedEarly
import Poly.SortedOut

/-! # Selecting direct, circuit and terminal procedures on the same layout -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

def meets (R T : Rows) (d : Record) (x i : ℕ) :=
  let s := row (fibers d) i
  decide (howMany R s + (if i == x || covered T s then 0 else 1) +
    (if i == x then 2 else 0) ≤ 2 + allowance d i)

def switches (j : Job) (w : Solution) :=
  (roundMembers j.1.2).filter fun i => (declined j w).contains i &&
    meets (dropTable j w) (gates (j.1,w)) j.1.2 j.2 i

def terminals (j : Job) (w : Solution) :=
  (declined j w).filter fun i => !(switches j w).contains i

def recipe (j : Job) (w : Solution) : Script :=
  ((graph j.1 w.1,distribute j.1.2 (declined j w) (gates (j.1,w)) (tickets j.1 w j.2)),
    switches j w)

abbrev EWJob := encPair EJob ESol

section
variable {α : Type} {e : α ↪ List Bool} {R T : α → Rows} {s : α → List ℕ}
  {D : α → Record} {a b : α → ℕ}

@[fun_prop] theorem howMany_time (hr : ComputableInPolyTime R e ER)
    (hs : ComputableInPolyTime s e EL) :
    ComputableInPolyTime (fun x => howMany (R x) (s x)) e encUnary := by
  unfold howMany
  fun_prop

@[fun_prop] theorem covered_time (hr : ComputableInPolyTime R e ER)
    (hs : ComputableInPolyTime s e EL) :
    ComputableInPolyTime (fun x => covered (R x) (s x)) e encBool := by
  unfold covered
  fun_prop

@[fun_prop] theorem meets_time (hr : ComputableInPolyTime R e ER) (ht : ComputableInPolyTime T e ER)
    (hd : ComputableInPolyTime D e ERecord) (ha : ComputableInPolyTime a e encUnary)
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x => meets (R x) (T x) (D x) (a x) (b x)) e encBool := by
  unfold meets
  fun_prop

theorem filtering {u t : α → List ℕ}
    (hr : ComputableInPolyTime R e ER) (ht : ComputableInPolyTime T e ER)
    (hd : ComputableInPolyTime D e ERecord) (ha : ComputableInPolyTime a e encUnary)
    (hu : ComputableInPolyTime u e EL) (hv : ComputableInPolyTime t e EL) :
    ComputableInPolyTime (fun x => (u x).filter fun i =>
      (t x).contains i && meets (R x) (T x) (D x) (a x) i) e EL := by
  unfold EL at *
  fun_prop

theorem excluding {u t : α → List ℕ}
    (hu : ComputableInPolyTime u e EL) (hv : ComputableInPolyTime t e EL) :
    ComputableInPolyTime (fun x => (u x).filter fun i => !(t x).contains i) e EL := by
  unfold EL at *
  fun_prop

end

theorem switches_time :
    ComputableInPolyTime (fun a : Job × Solution => switches a.1 a.2) EWJob EL := by
  have hj := fst EJob ESol
  have hw := snd EJob ESol
  have hd := hj.fst'.snd'
  have hr := roundMembers_time.comp hd
  have hg := gates_time.comp (hj.fst'.prod hw)
  have hm := graph_time.comp (hj.fst'.prod hw.fst')
  have hy := ramps_time hm (ranks_time hd hw)
  exact filtering hy hg hd hj.snd' hr declined_time

theorem terminals_time :
    ComputableInPolyTime (fun a : Job × Solution => terminals a.1 a.2) EWJob EL :=
  excluding declined_time switches_time

theorem recipe_time :
    ComputableInPolyTime (fun a : Job × Solution => recipe a.1 a.2) EWJob encScript := by
  have hp := (fst EJob ESol).fst'
  have hw := snd EJob ESol
  have hg := gates_time.comp (hp.prod hw)
  have ht := plainScript_time.fst'.snd'
  exact (plainScript_time.fst'.fst'.prod
    (distribute_time hp.snd' declined_time hg ht)).prod switches_time

end Poly.Layout.Physical
