import Poly.SortedTrials
import Poly.SortedHybrid
import Poly.MarkInside

/-! # An alternative request table for internal terminal incidences -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}


def alternate (j : Job) (w : Solution) : Script :=
  let s := recipe j w
  ((s.1.1,distribute j.1.2 (terminals j w) (innerGates (j.1,w)) s.1.2),s.2)

theorem alternate_time :
    ComputableInPolyTime (fun a : Job × Solution => alternate a.1 a.2) EWJob encScript := by
  have hp := (fst EJob ESol).fst'
  have hg := innerGates_time.comp (hp.prod (snd EJob ESol))
  exact (recipe_time.fst'.fst'.prod
    (distribute_time hp.snd' terminals_time hg recipe_time.fst'.snd')).prod recipe_time.snd'
def interiorInput (j : Job) : Weave.Hybrid.Task :=
  let a := named j
  let w := layout a
  ((j,w),(alternate a w,terminals a w))


def secondRun (j : Job) := execute (interiorInput j)

def interiorTrials (p : Input) := (List.range (order p.2)).flatMap (fun i => secondRun (p,i))

set_option maxHeartbeats 1000000 in
theorem interiorInput_time : ComputableInPolyTime interiorInput EJob Weave.Hybrid.ETask := by
  have hw := layout_time.comp named_time
  have h := named_time.prod hw
  have hz := (alternate_time.prod terminals_time).comp h
  have ht := (id'.prod hw).prod hz
  exact ht

theorem secondRun_time : ComputableInPolyTime secondRun EJob encMasks :=
  execute_time.comp interiorInput_time

theorem interiorTrials_time : ComputableInPolyTime interiorTrials EI encMasks := by
  refine flatMapWithInput (f:=fun p : Input => fun i => secondRun (p,i))
    (list:=fun p : Input => List.range (order p.2)) ?_ secondRun_time
  fun_prop

theorem triedInside (h : Recorded d C) (v : Fin n) {r : C.Piece}
    (hv : C.owner v = r) (he : w = layout (job d C r))
    (hb : Bounds C (Weave.Hybrid.run ((graphInput G,d),v.val) w (alternate (job d C r) w)
      (terminals (job d C r) w))) :
    Bounds C (interiorTrials (graphInput G,d)) := by
  have hq : named ((graphInput G,d),v.val) = job d C r := by rw [named,job,←hv,name_owner h]
  subst w
  refine more hb ?_
  intro x hx
  exact List.mem_flatMap.mpr ⟨v.val,List.mem_range.mpr (by rw [order_eq h]; exact v.isLt),
    by simpa only [secondRun,execute,interiorInput,hq] using hx⟩

end Poly.Layout.Physical
