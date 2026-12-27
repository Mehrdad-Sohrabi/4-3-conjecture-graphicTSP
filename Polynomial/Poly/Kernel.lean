import Poly.RimPair
import Poly.SpareSpec
import Poly.Match

/-! # A primitive-kernel machine with no witness or matching advice

Input is a kernel and a distinguished edge index. The machine reads
the endpoints, constructs a nonseparating induced rim, tests the other
end by reachability, and in the two-rim branch finds a simultaneous
perfect matching. The law is stored by its matching masks. The
corresponding two-factors are the complements.
-/
namespace Poly.Kernel
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap.Adaptive Gap.Adaptive.Peripheral Poly.Matching.Batch Poly.Matching.Graph Poly.Coupling
abbrev In := MGraph × ℕ
abbrev encIn := encPair encMGraph encUnary

def first (p : In) := Rim.solve ((p.1,(p.1.endsN p.2).1),[(p.1.endsN p.2).2])
def follow (p : In) : Rim.Input := ((p.1,(p.1.endsN p.2).2),first p)
def second (p : In) := Rim.solve (follow p)
def single (p : In) := (Rim.choices p.1 (p.1.endsN p.2).2 (first p)).isEmpty
def picked (p : In) := Spare.pick (p.1,p.2,first p,second p)
def align (p : MGraph × List Bool) :=
  (List.range p.1.edges.length).map (fun i => getDB p.2 i)
def special (p : In) := align (p.1,picked p)

def distribution (p : In) :=
  if single p then ordinaryMachine p.1 else distinguishedMachine (p.1,special p)

theorem first_time : ComputableInPolyTime first encIn (encList encUnary) := by
  apply Rim.solve_time.comp (g:=fun p : In => ((p.1,(p.1.endsN p.2).1),[(p.1.endsN p.2).2]))
  unfold encIn Rim.encIn
  polytime

theorem follow_time : ComputableInPolyTime follow encIn Rim.encIn := by
  have he := endsN_polytime
  exact ((fst _ _).prod he.snd').prod first_time

theorem second_time : ComputableInPolyTime second encIn (encList encUnary) :=
  Rim.solve_time.comp follow_time

theorem single_time : ComputableInPolyTime single encIn encBool :=
  isEmpty' (Rim.choices_time.comp follow_time)

theorem picked_time : ComputableInPolyTime picked encIn encBoolList :=
  Spare.pick_time.comp ((fst _ _).prod ((snd _ _).prod (first_time.prod second_time)))

theorem special_time : ComputableInPolyTime special encIn maskCode := by
  have h : ComputableInPolyTime align (encPair encMGraph encBoolList) maskCode := by
    unfold align maskCode
    polytime
  exact h.comp ((fst _ _).prod picked_time)

theorem distribution_time : ComputableInPolyTime distribution encIn lawCode :=
  ComputableInPolyTime.ite single_time (ordinaryMachine_time.comp (fst _ _))
    (distinguishedMachine_time.comp ((fst _ _).prod special_time))

theorem distribution_machine : RunsInPolyTime encIn lawCode distribution :=
  runsInPolyTime_of_computableInPolyTime distribution_time

variable {G : MGraph}

theorem align_eq (x : List Bool) : G.edgeSet (align (G,x)) = G.edgeSet x := by
  funext e
  have hi : e.val < (align (G,x)).length := by simp [align]
  apply propext
  unfold MGraph.edgeSet
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  simp [align,getDB]

end Poly.Kernel
