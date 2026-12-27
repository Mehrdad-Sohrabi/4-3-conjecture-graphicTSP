import Poly.UnlockSupply

/-! # Simultaneous insertion of two induced terminal tables
All pairs of entries and all four states are scheduled, so selecting the
two appropriate shores requires no oracle. -/
namespace Poly.Unlock.Patches
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Repair Poly.Trim Poly.PrismCost Poly.Unlock.Seam

abbrev Sheet := List ℕ × Rows
abbrev ES := encPair EL Trim.ER
abbrev ED := encPair ES ES

def picks (w : Detached.Entry) : List Sheet := [(w.2.1,w.2.2.1),(w.2.1,w.2.2.2)]
def pool (l : List Detached.Entry) := l.flatMap picks
def sheets (A : Rows) := pool (Detached.list A)
def couples (l : List Sheet) := l.flatMap fun x => l.map fun y => (x,y)

def paint (n : ℕ) (B : Rows) (s t : Sheet) : Rows :=
  fill n fun i j => matrixEntry B i j + Bud.slip s.1 s.2 i j + Bud.slip t.1 t.2 i j

def menu (p : Trim.Pair) := (couples (sheets p.1)).map fun z =>
  paint p.1.length p.2 z.1 z.2

theorem pool_time : ComputableInPolyTime pool (encList Detached.EEntry) (encList ES) := by
  unfold pool picks ES Detached.EEntry Trim.EP EC encE Trim.ER EL
  polytime

theorem couples_time : ComputableInPolyTime couples (encList ES) (encList ED) := by
  unfold couples ED
  polytime

theorem paint_time : ComputableInPolyTime
    (fun p : ℕ × Rows × Sheet × Sheet => paint p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair Trim.ER ED)) Trim.ER := by
  unfold paint
  apply fill_time
  · exact fst _ _
  unfold Bud.slip matrixEntry ED ES Trim.ER EL
  fun_prop

theorem menu_by_time {g : Rows → List (Sheet × Sheet)} (hg : ComputableInPolyTime g Trim.ER (encList ED)) :
    ComputableInPolyTime (fun p : Trim.Pair => (g p.1).map fun z =>
      paint p.1.length p.2 z.1 z.2) Trim.EP (encList Trim.ER) := by
  have hp := fst Trim.EP ED
  exact mapWithInput (f:=fun p : Trim.Pair => fun z : Sheet × Sheet =>
      paint p.1.length p.2 z.1 z.2) (hg.comp (fst _ _))
    (paint_time.comp (((length_list EL).comp hp.fst').prod (hp.snd'.prod (snd _ _))))

theorem menu_time : ComputableInPolyTime menu Trim.EP (encList Trim.ER) :=
  menu_by_time (couples_time.comp (pool_time.comp Detached.list_time))

theorem machine : RunsInPolyTime Trim.EP (encList Trim.ER) menu :=
  runsInPolyTime_of_computableInPolyTime menu_time

end Poly.Unlock.Patches
