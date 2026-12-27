import Poly.ArmRun
import Poly.LoansInward
import Poly.InsidePay

/-! # Single-exit switches with a price test on the shared law

All original terminal pieces enter automatically. Every additional piece
must pass the computed discount test on the new script. -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open Poly.Weave Poly.Kernel

def armInward (j : Job) (w : Solution) (v : ℕ) :=
  terminals j w ++ Loans.choices (((j.1,v),w),Outer.joint (armScript j w).1) j.2

def armInput (j : Job) : Hybrid.Task :=
  let a := named j
  let w := layout a
  ((j,w),(armScript a w,terminals a w))

def armPass (j : Job) := execute (Loans.stage (armInput j))

def armTrials (p : Input) := (List.range (order p.2)).flatMap (fun i => armPass (p,i))

set_option maxHeartbeats 1000000 in
theorem armInput_time : ComputableInPolyTime armInput EJob Hybrid.ETask := by
  have hw := layout_time.comp named_time
  have h := named_time.prod hw
  have hz := (armScript_time.prod terminals_time).comp h
  exact (id'.prod hw).prod hz

theorem armPass_time : ComputableInPolyTime armPass EJob encMasks :=
  execute_time.comp (Loans.stage_time.comp armInput_time)

theorem armTrials_time : ComputableInPolyTime armTrials EI encMasks := by
  refine flatMapWithInput (f:=fun p : Input => fun i => armPass (p,i))
    (list:=fun p : Input => List.range (order p.2)) ?_ armPass_time
  fun_prop

open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece} {v : Fin n}

theorem arm_tried (h : Recorded d C) (v : Fin n) {r : C.Piece}
    (hv : C.owner v = r) (he : w = layout (job d C r))
    (hb : Bounds C (Hybrid.run ((graphInput G,d),v.val) w (armScript (job d C r) w)
      (armInward (job d C r) w v.val))) :
    Bounds C (armTrials (graphInput G,d)) := by
  have hq : named ((graphInput G,d),v.val) = job d C r := by rw [named,job,←hv,name_owner h]
  subst w
  refine more hb ?_
  intro x hx
  refine List.mem_flatMap.mpr ⟨v.val,List.mem_range.mpr (by rw [order_eq h]; exact v.isLt),?_⟩
  simp only [armPass,execute,Loans.stage,armInput,hq]
  exact hx

theorem arm_iff (h : Recorded d C) (hw : Written d C X w)
    (hd : 0 < (Outer.joint (armScript (job d C r) w).1).den) :
    name d C k ∈ armInward (job d C r) w v.val ↔
      Leaves d C w r k ∨ k ≠ r ∧ InnerEarns d X w v
        (Outer.joint (armScript (job d C r) w).1) k (Wiring.base k - 1) := by
  rw [armInward,List.mem_append,Loans.choices,List.mem_filter]
  simp only [job,name_mem h k,true_and,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,beq_iff_eq,(name_inj h).eq_iff]
  exact or_congr Iff.rfl (and_congr_right fun _ => Loans.exact_test h hw hd)

end Poly.Layout.Physical
