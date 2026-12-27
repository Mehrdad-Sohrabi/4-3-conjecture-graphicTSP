import Poly.LoansSweep
import Poly.LoansTime

/-! # Turing-machine cost of the revised terminal tags -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open Poly.Weave Poly.Kernel

namespace Loans

theorem choices_time : ComputableInPolyTime (fun p : Account × ℕ => choices p.1 p.2)
    EQ EL := by
  have hs := pieces_time (fst EA encUnary).fst'.fst'.fst'.snd'
  have hk := ((fst EQ encUnary).fst').prod (snd _ _)
  have hx := cheap_time.comp hk
  have hb : ComputableInPolyTime (fun x : Question × ℕ => !(x.2 == x.1.2))
      (encPair EQ encUnary) encBool := by
    fun_prop
  exact filterWithInput (test:=fun x : Question => fun i => !(i == x.2) && cheap (x.1,i))
    hs (bool_and' hb hx)

theorem stage_time : ComputableInPolyTime stage Hybrid.ETask Hybrid.ETask := by
  have ha := fst (encPair EJob ESol) (encPair encScript EL)
  have hb := snd (encPair EJob ESol) (encPair encScript EL)
  have hc := ha.prod (Outer.joint_time.comp hb.fst'.fst')
  have hr := (named_time.comp ha.fst').snd'
  have hs := choices_time.comp (hc.prod hr)
  exact ha.prod (hb.fst'.prod (listAppend' hb.snd' hs))

theorem pass_time : ComputableInPolyTime pass EJob encMasks :=
  execute_time.comp (stage_time.comp prepare_time)

end Loans

theorem loans_time : ComputableInPolyTime loans EI encMasks := by
  refine flatMapWithInput (f:=fun p : Input => fun i => Loans.pass (p,i))
    (list:=fun p : Input => List.range (order p.2)) ?_ Loans.pass_time
  fun_prop

theorem loans_machine : RunsInPolyTime EI encMasks loans :=
  runsInPolyTime_of_computableInPolyTime loans_time

end Poly.Layout.Physical
