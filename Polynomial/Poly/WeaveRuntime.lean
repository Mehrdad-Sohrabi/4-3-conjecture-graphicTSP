import Poly.WeaveRun
import Poly.WeaveTask

/-! # Complexity of the mixed conditional search -/
namespace Poly.Weave.Hybrid
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts
open Poly.Coupling

abbrev ESample := encPair ETask EB
abbrev ECell := encPair ESample encUnary

theorem entry_time : ComputableInPolyTime (fun z : (Task × List Bool) × ℕ =>
    entry z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2 z.1.2 z.2) ECell ER := by
  have ht := (fst ESample encUnary).fst'
  have hj := ht.fst'.fst'
  have hw := ht.fst'.snd'
  have hs := ht.snd'.fst'
  have hd := hj.fst'.snd'
  have hx := (fst ESample encUnary).snd'
  have hi := snd ESample encUnary
  have hp := shared_time.comp (ht.fst'.prod hx)
  have hu := station_time.comp ((hj.fst'.prod hw).prod hi)
  have ho := offer_time.comp (((order' hd).prod hp).prod hu)
  have hb := best_time.comp (((hostRows_time.comp hj.fst'.fst').prod hp).prod ho)
  have hh := compile_time.comp (hd.prod hs)
  have hh' := change_time.comp ((hs.fst'.fst'.prod hh.snd').prod hx)
  have hc := copies_time.comp ((((hd.prod hw).prod hs.fst'.fst').prod hh').prod hi)
  exact ComputableInPolyTime.ite (ComputableInPolyTime.contains ht.snd'.snd' hi) hb hc

theorem output_time : ComputableInPolyTime (fun z : Task × List Bool =>
    output z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2) ESample EB := by
  have hp := (fst ETask EB).fst'.fst'.fst'
  have ht := mapWithInput (f:=fun a : Task × List Bool =>
    entry a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2) (pieces_time hp.snd') entry_time
  have hm := Block.Pieces.add_time.comp ((order' hp.snd').prod ht)
  exact extract_time.comp ((mgraphOfInput_polytime.comp hp.fst').prod hm)

theorem sweep_time {f : Task × List Bool → List Bool}
    (hf : ComputableInPolyTime f ESample EB) :
    ComputableInPolyTime (fun z : Task =>
      (Outer.joint z.2.1.1).cells.map fun y => f (z,y.value))
    ETask encMasks := by
  have hs := (snd (encPair EJob ESol) (encPair encScript EL)).fst'
  have hl := Machine.law_parts.comp (Outer.joint_time.comp hs.fst')
  have ht := fst ETask (Machine.encCell EB)
  exact mapWithInput (f:=fun z : Task => fun i : Cell (List Bool) =>
    f (z,i.value)) hl.snd'
    (hf.comp (ht.prod (Machine.value_time (snd _ _))))

theorem run_time : ComputableInPolyTime (fun z : Task => run z.1.1 z.1.2 z.2.1 z.2.2)
    ETask encMasks := sweep_time output_time

theorem machine : RunsInPolyTime ETask encMasks
    (fun z => run z.1.1 z.1.2 z.2.1 z.2.2) :=
  runsInPolyTime_of_computableInPolyTime run_time

end Poly.Weave.Hybrid
