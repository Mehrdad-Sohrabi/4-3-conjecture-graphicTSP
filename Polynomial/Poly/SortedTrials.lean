import Poly.SortedChoose
import Poly.WeaveRuntime

/-! # Executing the combined algorithm at every possible anchor -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

def named (j : Job) : Job := (j.1,leader j.1.2 j.2)

def prepare (j : Job) : Weave.Hybrid.Task :=
  let a := named j
  let w := layout a
  ((j,w),(recipe a w,terminals a w))

def execute (z : Weave.Hybrid.Task) := Weave.Hybrid.run z.1.1 z.1.2 z.2.1 z.2.2

def attempt (j : Job) := execute (prepare j)

def trials (p : Input) := (List.range (order p.2)).flatMap (fun i => attempt (p,i))

theorem named_time : ComputableInPolyTime named EJob EJob :=
  (fst EI encUnary).prod (leader_time (fst EI encUnary).snd' (snd _ _))

set_option maxHeartbeats 1000000 in
theorem prepare_time : ComputableInPolyTime prepare EJob Weave.Hybrid.ETask := by
  have hw := layout_time.comp named_time
  have h := named_time.prod hw
  have hz := (recipe_time.prod terminals_time).comp h
  have ht := (id'.prod hw).prod hz
  exact ht

theorem execute_time : ComputableInPolyTime execute Weave.Hybrid.ETask encMasks :=
  Weave.Hybrid.run_time

theorem attempt_time : ComputableInPolyTime attempt EJob encMasks :=
  execute_time.comp prepare_time

theorem trials_time : ComputableInPolyTime trials EI encMasks := by
  refine flatMapWithInput (f:=fun p : Input => fun i => attempt (p,i))
    (list:=fun p : Input => List.range (order p.2)) ?_ attempt_time
  fun_prop

theorem tried (h : Recorded d C) (v : Fin n) {r : C.Piece}
    (hv : C.owner v = r) (he : w = layout (job d C r))
    (hb : Bounds C (Weave.Hybrid.run ((graphInput G,d),v.val) w (recipe (job d C r) w)
      (terminals (job d C r) w))) :
    Bounds C (trials (graphInput G,d)) := by
  have hq : named ((graphInput G,d),v.val) = job d C r := by rw [named,job,←hv,name_owner h]
  subst w
  refine more hb ?_
  intro x hx
  exact List.mem_flatMap.mpr ⟨v.val,List.mem_range.mpr (by rw [order_eq h]; exact v.isLt),
    by simpa only [attempt,execute,prepare,hq] using hx⟩

end Poly.Layout.Physical
