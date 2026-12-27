import Poly.PlainTime

namespace Poly.Plain
open Poly.Layout Poly.Pathway GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

theorem jobs_work : ComputableInPolyTime (fun u : Work => jobs (search u.2)) EW (encList EJ) :=
  jobs_time.comp (search_time.comp (snd _ _))

theorem single_time : ComputableInPolyTime single EW (encList EJ) := by
  unfold single
  have h := fst EW EJ
  have hj := snd EW EJ
  refine filterWithInput (encA:=EJ) (encIn:=EW) (list:=fun u : Work => jobs (search u.2)) (test:=fun u (j : Job) => separate u.1.2 j &&
    (instant u j || !(spares u j).isEmpty)) jobs_work ?_
  exact (bool_and' (separate_time h.fst'.snd' hj) (bool_or' (instant_time h hj)
      (bnot_time ((listIsEmpty' _).comp (spares_time h hj)))))

theorem twins_time : ComputableInPolyTime twins EW (encList EJ) := by
  have hh : ComputableInPolyTime (fun j : Job =>
      decide (2 ≤ other j.1 j.2.1) || decide (2 ≤ other j.1 j.2.2)) EJ encBool := by
    fun_prop
  exact (ComputableInPolyTime.filter hh).comp jobs_work

theorem distinct_time : ComputableInPolyTime distinct EW (encList EJ) := by
  unfold distinct
  refine filterWithInput (encA:=EJ) (encIn:=EW) (list:=fun u : Work => jobs (search u.2)) (test:=fun u => separate u.1.2) jobs_work ?_
  exact (separate_time (fst EW EJ).fst'.snd' (snd _ _))

variable {α : Type} {e : α ↪ List Bool} {u : α → Work} {j : α → Job} {r : α → Layout.Pair}

theorem reserve_time (hu : ComputableInPolyTime u e EW)
    (hj : ComputableInPolyTime j e EJ) :
    ComputableInPolyTime (fun x => reserve (u x) (j x)) e Layout.EP :=
  ComputableInPolyTime.ite (instant_time hu hj) (const (0,0))
    (listHeadDWithInput (spares_time hu hj) (const (0,0)))

theorem course_time (hu : ComputableInPolyTime u e EW)
    (hj : ComputableInPolyTime j e EJ) (hr : ComputableInPolyTime r e Layout.EP) :
    ComputableInPolyTime (fun x => asCourse (u x) (j x) (r x)) e EO := by
  have h := trace_time.comp ((search_time.comp hu.snd').prod hj)
  exact hj.fst'.prod (h.fst'.prod (h.snd'.prod hr))

theorem third_time (hu : ComputableInPolyTime u e EW)
    (hj : ComputableInPolyTime j e EJ) :
    ComputableInPolyTime (fun x => thirds (u x) (j x)) e ET := by
  have hp := nearby_time (search_time.comp hu.snd') hj.fst'
  refine filterWithInput (encA:=EK) (list:=fun x => nearby (search (u x).2) (j x).1) (test:=fun x (z : Link) => apartPt (u x).1.2 (j x) z.1) hp ?_
  exact (apart_time (hu.fst'.snd'.comp (fst _ _)) (hj.comp (fst _ _)) (snd _ _).fst')

theorem spokes_time (hu : ComputableInPolyTime u e EW)
    (hj : ComputableInPolyTime j e EJ) :
    ComputableInPolyTime (fun x => asSpokes (u x) (j x)) e EO := by
  have hd := listHeadDWithInput (third_time hu hj) (const default)
  have hl := cons' hj.snd'.fst' (cons' hj.snd'.snd' (cons' hd (const [])))
  exact hj.fst'.prod (hl.prod ((const []).prod (const (0,0))))

theorem choose_time : ComputableInPolyTime choose EW EO := by
  have h₁ := listHeadDWithInput single_time (const default)
  have h₂ := listHeadDWithInput twins_time (const default)
  have h₃ := listHeadDWithInput distinct_time (const default)
  exact ComputableInPolyTime.ite (bnot_time ((listIsEmpty' _).comp single_time))
    (course_time id' h₁ (reserve_time id' h₁))
    (ComputableInPolyTime.ite (bnot_time ((listIsEmpty' _).comp twins_time))
      (course_time id' h₂ (const (0,0))) (spokes_time id' h₃))

theorem perform_time : ComputableInPolyTime perform Dispatch.EIS EO :=
  choose_time.comp ((snd Layout.EP ES).fst'.prod Dispatch.stage_time)

theorem machine : RunsInPolyTime Dispatch.EIS EO perform :=
  runsInPolyTime_of_computableInPolyTime perform_time

end Poly.Plain
