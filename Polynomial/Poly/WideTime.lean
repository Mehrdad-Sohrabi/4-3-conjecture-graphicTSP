import Poly.WideCore

/-! # Complexity of the mixed conditional search -/
namespace Poly.Weave.Wide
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

variable {f : Desk → Station}

theorem entry_time (hf : ComputableInPolyTime f EDesk Weave.ES) : ComputableInPolyTime (fun z : (Hybrid.Task × List Bool) × ℕ =>
    entry f z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2 z.1.2 z.2) Hybrid.ECell ER := by
  have ht := (fst Hybrid.ESample encUnary).fst'
  have hj := ht.fst'.fst'
  have hw := ht.fst'.snd'
  have hs := ht.snd'.fst'
  have hd := hj.fst'.snd'
  have hx := (fst Hybrid.ESample encUnary).snd'
  have hi := snd Hybrid.ESample encUnary
  have hp := Hybrid.shared_time.comp (ht.fst'.prod hx)
  have hu := hf.comp ((hj.fst'.prod hw).prod hi)
  have ho := offer_time.comp (((order' hd).prod hp).prod hu)
  have hb := best_time.comp (((hostRows_time.comp hj.fst'.fst').prod hp).prod ho)
  have hh := compile_time.comp (hd.prod hs)
  have hh' := change_time.comp ((hs.fst'.fst'.prod hh.snd').prod hx)
  have hc := Hybrid.copies_time.comp ((((hd.prod hw).prod hs.fst'.fst').prod hh').prod hi)
  exact ComputableInPolyTime.ite (ComputableInPolyTime.contains ht.snd'.snd' hi) hb hc

theorem output_time (hf : ComputableInPolyTime f EDesk Weave.ES) : ComputableInPolyTime (fun z : Hybrid.Task × List Bool =>
    output f z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2) Hybrid.ESample Hybrid.EB := by
  have hp := (fst Hybrid.ETask Hybrid.EB).fst'.fst'.fst'
  have ht := mapWithInput (f:=fun a : Hybrid.Task × List Bool =>
    entry f a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2) (pieces_time hp.snd') (entry_time hf)
  have hm := Block.Pieces.add_time.comp ((order' hp.snd').prod ht)
  exact extract_time.comp ((mgraphOfInput_polytime.comp hp.fst').prod hm)


abbrev EFirst := encPair (encPair (encPair EJob ESol) ELaw) EL

theorem task_time : ComputableInPolyTime
    (fun z : Task => task z.1.1.1.1 z.1.1.1.2 z.1.2 z.2) ETask Hybrid.ETask := by
  have h := fst EFirst EL
  have j := h.fst'.fst'
  have hg := Poly.Layout.Physical.graph_time.comp (j.fst'.fst'.prod j.snd'.fst')
  exact j.prod (((hg.prod (const [])).prod h.snd').prod (snd EFirst EL))

theorem sweep_time {g : Hybrid.Task × List Bool → List Bool}
    (hg : ComputableInPolyTime g Hybrid.ESample Hybrid.EB) :
    ComputableInPolyTime (fun z : Task =>
      z.1.1.2.cells.map fun y => g (task z.1.1.1.1 z.1.1.1.2 z.1.2 z.2,y.value))
    ETask encMasks := by
  have hl := Machine.law_parts.comp (fst EFirst EL).fst'.snd'
  have ht := fst ETask (Machine.encCell Hybrid.EB)
  exact mapWithInput (f:=fun z : Task => fun i : Cell (List Bool) =>
    g (task z.1.1.1.1 z.1.1.1.2 z.1.2 z.2,i.value)) hl.snd'
    (hg.comp ((task_time.comp ht).prod (Machine.value_time (snd _ _))))

theorem run_time (hf : ComputableInPolyTime f EDesk Weave.ES) :
    ComputableInPolyTime (fun z : Task => run f z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2)
      ETask encMasks := sweep_time (output_time hf)

theorem machine (hf : ComputableInPolyTime f EDesk Weave.ES) :
    RunsInPolyTime ETask encMasks
      (fun z => run f z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) :=
  runsInPolyTime_of_computableInPolyTime (run_time hf)

end Poly.Weave.Wide
