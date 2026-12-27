import Poly.CoupleSourceSpec
import Poly.CutMachine

/-!
# Evaluating the computed cut tree

A job in the generated split tree consumes the cubic kernel only.
Two-vertex kernels use the fixed three-edge distribution. Larger
leaves distinguish the first edge. The root layout and physical
graph are needed only for the final terminal readouts.
-/

namespace Poly.Coupling.Source
open Stack Stack.Bits Machine Physical
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

def convert (e : Cut.Entry) : Command :=
  if e.2.1 then (some e.2.2,none)
  else if e.1.1.card = 2 then (none,none) else (none,some (e.1.1,0))

def compile (G : MGraph) (n : ℕ) : Program := (Cut.build G n).map convert
def program (G : MGraph) := compile G G.card
def evaluate := run ∘ program

theorem convert_time : ComputableInPolyTime convert Cut.recordCode encCommand := by
  have h := snd (encPair encMGraph Cut.E) (encPair encBool Cut.U)
  have hg := (fst (encPair encMGraph Cut.E) (encPair encBool Cut.U)).fst'
  have he : ComputableInPolyTime (fun e : Cut.Entry => decide (e.1.1.card = 2))
      Cut.recordCode encBool := by
    unfold MGraph.card
    polytime
  have hx := ((optionSome U).comp h.snd').prod (const (encOut:=encSeed) none)
  have hy := (const (encOut:=encOption U) none).prod
    ((optionSome Kernel.encIn).comp (hg.prod (const 0)))
  unfold convert
  simpa only [decide_eq_true_eq,Function.comp_apply] using ComputableInPolyTime.ite h.fst' hx
    (ComputableInPolyTime.ite he (const (none,none)) hy)

theorem program_time : ComputableInPolyTime program encMGraph encProgram :=
  mapWithInput (f:=fun _ => convert) Cut.tree_time (convert_time.comp (snd _ _))

theorem evaluate_time : ComputableInPolyTime evaluate encMGraph (encLaw E) :=
  run_time.comp program_time

theorem evaluate_machine : RunsInPolyTime encMGraph (encLaw E) evaluate :=
  runsInPolyTime_of_computableInPolyTime evaluate_time

abbrev Input (ι : Type) := (MGraph × MGraph) × List ℕ × ι
abbrev encInput {ι : Type} (i : ι ↪ List Bool) :=
  encPair (encPair encMGraph encMGraph) (encPair I i)

def request {ι : Type} (x : Input ι) : Request ι := ((x.1.1,program x.1.2),x.2)
def computeTwo := dummy ∘ request
def computeThree := hub ∘ request

theorem request_time {ι : Type} (i : ι ↪ List Bool) :
    ComputableInPolyTime request (encInput i) (encRequest i) := by
  have h := fst (encPair encMGraph encMGraph) (encPair I i)
  exact (h.fst'.prod (program_time.comp h.snd')).prod (snd _ _)

theorem computeTwo_time : ComputableInPolyTime computeTwo (encInput encUnary) encDummy :=
  dummy_time.comp (request_time _)

theorem computeThree_time : ComputableInPolyTime computeThree (encInput (encPair encUnary encUnary))
    (encHub encThree) :=
  hub_time.comp (request_time _)

theorem computeTwo_machine : RunsInPolyTime (encInput encUnary) encDummy computeTwo :=
  runsInPolyTime_of_computableInPolyTime computeTwo_time

theorem computeThree_machine : RunsInPolyTime (encInput (encPair encUnary encUnary))
    (encHub encThree) computeThree :=
  runsInPolyTime_of_computableInPolyTime computeThree_time

variable {G : MGraph} {n : ℕ}

theorem compile_leaf (h : Cut.options G = []) (n : ℕ) :
    compile G n = if G.card = 2 then [(none,none)] else [(none,some (G,0))] := by
  simp only [compile,Cut.stop h,List.map_singleton,convert,Cut.job,Bool.false_eq_true,ite_false]
  split <;> rfl

theorem compile_join (h : Cut.options G ≠ []) (n : ℕ) :
    compile G (n+1) = join (compile (Cut.child G (Cut.pick G) true) n)
      (compile (Cut.child G (Cut.pick G) false) n) (Cut.wire G (Cut.pick G)) := by
  rw [compile,Cut.branch h,List.map_append,List.map_append]
  rfl

end Poly.Coupling.Source
