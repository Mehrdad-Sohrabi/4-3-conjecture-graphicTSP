import Poly.Blocks

/-! # One deterministic lifting of local block routines
Use the original edge indices, so that the physical multiplicities
produced by each call are added without relabelling. A local routine
can leave trailing zeros out of its vector.
-/
namespace Poly.Block
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Input
open Turing.MultiTapeTM ComputableInPolyTime
abbrev encEntry := encPair encUnary (encPair encUnaryList encUnaryList)
abbrev encCall := encPair encMGraph encEntry
abbrev Routine := MGraph × Entry → List ℕ

def aggregate (H : MGraph) (ls : Menu) :=
  (List.range H.edges.length).map fun i => (ls.map fun l => getDN l i).sum

def group (f : Routine) (H : MGraph) (bs : Entries) : List ℕ :=
  aggregate H (bs.map (fun b => f (H,b)))

def batch (f : Routine) (H : MGraph) := group f H (blocks (H,0))
def supply (f : Routine) (g : GraphInput) := [batch f (mgraphOfInput g)]
def tour (f : Routine) := fromMenu (supply f)

theorem aggregate_time : ComputableInPolyTime (fun x : MGraph × Menu => aggregate x.1 x.2)
    (encPair encMGraph encMenu) (encList encUnary) := by
  unfold aggregate encMenu
  polytime

theorem batch_time {f : Routine} (hf : ComputableInPolyTime f encCall (encList encUnary)) :
    ComputableInPolyTime (batch f) encMGraph (encList encUnary) := by
  have hb := isBlocksAlg_blocks.1.comp (g:=fun H : MGraph => (H,0))
    (id'.prod (const 0))
  have hs : ComputableInPolyTime (fun H => (blocks (H,0)).map (fun b => f (H,b)))
      encMGraph encMenu := mapWithInput hb hf
  exact aggregate_time.comp (id'.prod hs)

theorem supply_time {f : Routine} (hf : ComputableInPolyTime f encCall (encList encUnary)) :
    ComputableInPolyTime (supply f) encGraphInput encMenu := by
  have := (batch_time hf).comp mgraphOfInput_polytime
  unfold supply encMenu
  polytime

theorem tour_machine {f : Routine} (hf : ComputableInPolyTime f encCall (encList encUnary)) :
    RunsInPolyTime encGraphInput encVertexList (tour f) :=
  fromMenu_time (supply_time hf)

variable {H : MGraph}

theorem mult_at (ls : Menu) (e : H.Edge) :
    H.mult (aggregate H ls) e = (ls.map fun l => H.mult l e).sum := by
  have he : e.val < (aggregate H ls).length := by simp [aggregate]
  unfold MGraph.mult
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he]
  simp [aggregate,getDN]

theorem mult_nil (H : MGraph) (f : Routine) : H.mult (group f H []) = 0 := by
  funext e
  simp [group,mult_at]

theorem mult_cons (H : MGraph) (b : Entry) (bs : Entries) (f : Routine) :
    H.mult (group f H (b::bs)) = H.mult (f (H,b)) + H.mult (group f H bs) := by
  funext e
  simp [group,mult_at]

theorem length_group (f : Routine) (H : MGraph) (bs : Entries) :
    (group f H bs).sum = H.size (H.mult (group f H bs)) := by
  have he : List.ofFn (H.mult (group f H bs)) = group f H bs := by
    refine List.ext_getElem (by simp [group,aggregate]) fun i _ hi => ?_
    rw [List.getElem_ofFn]
    simp [MGraph.mult,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact (congrArg List.sum he.symm).trans List.sum_ofFn

end Poly.Block
