import Poly.LoansBound
import Poly.SortedOther

/-! # A second pass with exactly the same shared law -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open Poly.Weave Poly.Kernel

namespace Loans

def inward (j : Job) (w : Solution) (v : ℕ) :=
  terminals j w ++ choices (((j.1,v),w),Outer.joint (alternate j w).1) j.2

def insidePass (j : Job) := execute (stage (interiorInput j))

end Loans

def innerLoans (p : Input) := (List.range (order p.2)).flatMap (fun i => Loans.insidePass (p,i))

theorem insidePass_time : ComputableInPolyTime Loans.insidePass EJob encMasks :=
  execute_time.comp (Loans.stage_time.comp interiorInput_time)

theorem innerLoans_time : ComputableInPolyTime innerLoans EI encMasks := by
  refine flatMapWithInput (f:=fun p : Input => fun i => Loans.insidePass (p,i))
    (list:=fun p : Input => List.range (order p.2)) ?_ insidePass_time
  fun_prop

open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {d : Record} {w : Solution} {r : C.Piece}

theorem inner_tried (h : Recorded d C) (v : Fin n) {r : C.Piece}
    (hv : C.owner v = r) (he : w = layout (job d C r))
    (hb : Bounds C (Hybrid.run ((graphInput G,d),v.val) w (alternate (job d C r) w)
      (Loans.inward (job d C r) w v.val))) :
    Bounds C (innerLoans (graphInput G,d)) := by
  have hq : named ((graphInput G,d),v.val) = job d C r := by rw [named,job,←hv,name_owner h]
  subst w
  refine more hb ?_
  intro x hx
  refine List.mem_flatMap.mpr ⟨v.val,List.mem_range.mpr (by rw [order_eq h]; exact v.isLt),?_⟩
  simp only [Loans.insidePass,execute,Loans.stage,interiorInput,hq]
  exact hx

end Poly.Layout.Physical
