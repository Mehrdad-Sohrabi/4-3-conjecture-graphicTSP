import Poly.PatchedCore
namespace Poly.Weave.Wide.Patched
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

variable {f : Desk → Station} {g : Catalog}

theorem overlay_time : ComputableInPolyTime
    (fun z : ℕ × List Remote.Sheet × List Bool × Rows => overlay z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair encUnary (encPair ESheets (encPair Hybrid.EB ER))) ER := by
  unfold overlay
  apply Unlock.fill_time
  · exact fst _ _
  unfold ESheets Remote.ESheet Unlock.Patches.select Hybrid.EB Trim.EP matrixEntry ER EL
  polytime

theorem entry_time (hf : ComputableInPolyTime f EDesk Weave.ES)
    (hg : ComputableInPolyTime g EIndex ESheets) : ComputableInPolyTime (fun z : (Hybrid.Task × List Bool) × ℕ =>
    entry f g z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2 z.1.2 z.2) Hybrid.ECell ER := by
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
  have hl := hg.comp (((named_time.comp hj).prod hw).prod hi)
  have ht' := overlay_time.comp ((order' hd).prod (hl.prod (hx.prod hc)))
  exact ComputableInPolyTime.ite (ComputableInPolyTime.contains ht.snd'.snd' hi) hb ht'

theorem output_time (hf : ComputableInPolyTime f EDesk Weave.ES)
    (hg : ComputableInPolyTime g EIndex ESheets) : ComputableInPolyTime (fun z : Hybrid.Task × List Bool =>
    output f g z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2) Hybrid.ESample Hybrid.EB := by
  have hp := (fst Hybrid.ETask Hybrid.EB).fst'.fst'.fst'
  have ht := mapWithInput (f:=fun a : Hybrid.Task × List Bool =>
    entry f g a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2) (pieces_time hp.snd') (entry_time hf hg)
  have hm := Block.Pieces.add_time.comp ((order' hp.snd').prod ht)
  exact extract_time.comp ((mgraphOfInput_polytime.comp hp.fst').prod hm)


theorem run_time (hf : ComputableInPolyTime f EDesk Weave.ES)
    (hg : ComputableInPolyTime g EIndex ESheets) :
    ComputableInPolyTime (fun z : Task => run f g z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2)
      ETask encMasks := sweep_time (output_time hf hg)

theorem machine (hf : ComputableInPolyTime f EDesk Weave.ES)
    (hg : ComputableInPolyTime g EIndex ESheets) :
    RunsInPolyTime ETask encMasks
      (fun z => run f g z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) :=
  runsInPolyTime_of_computableInPolyTime (run_time hf hg)

end Poly.Weave.Wide.Patched
