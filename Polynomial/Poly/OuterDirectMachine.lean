import Poly.OuterDirectCore

/-! # Projecting all joint rows onto physical edge parities

Parallel labels on the same unordered physical edge are added modulo
two. Every cell of the joint law becomes one candidate, even when
several rows induce the same mask.
-/

namespace Poly.Outer.Direct
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Poly.Block.Matrix Poly.Repair
open Turing.MultiTapeTM ComputableInPolyTime Poly.Coupling Poly.Coupling.Stack
open Poly.Coupling.Stack.Bits

def uses (u v : ℕ × ℕ) : Bool :=
  (u.1 == v.1 && u.2 == v.2) || (u.1 == v.2 && u.2 == v.1)

def count (H : MGraph) (x : List Bool) (v : ℕ × ℕ) :=
  ((List.range H.edges.length).filter fun j => x.getD j false && uses (H.endsN j) v).length

def mask (G H : MGraph) (x : List Bool) :=
  G.edges.map fun v => decide (count H x v % 2 = 1)

def build (G : MGraph) (z : Outer.Input) :=
  (joint z).cells.map fun i => mask G z.1 i.value

def generate (f : Instance → Outer.Input) : Generator := fun p =>
  build (mgraphOfInput p.1) (f p)

def batch (f : Instance → List Outer.Input) : Generator := fun p =>
  (f p).flatMap (build (mgraphOfInput p.1))

theorem mask_time : ComputableInPolyTime
    (fun z : (MGraph × MGraph) × List Bool => mask z.1.1 z.1.2 z.2)
    (encPair (encPair encMGraph encMGraph) E) E := by
  unfold mask count uses E MGraph.endsN
  polytime

theorem build_time : ComputableInPolyTime (fun z : MGraph × Outer.Input => build z.1 z.2)
    (encPair encMGraph Outer.encInput) encMasks := by
  have h := Machine.law_parts.comp (joint_time.comp (snd encMGraph Outer.encInput))
  have hg := fst (encPair encMGraph Outer.encInput) (Machine.encCell E)
  exact mapWithInput h.snd' (mask_time.comp
    ((hg.fst'.prod hg.snd'.fst').prod (Machine.value_time (snd _ _))))

theorem build_machine : RunsInPolyTime (encPair encMGraph Outer.encInput) encMasks
    (fun z => build z.1 z.2) :=
  runsInPolyTime_of_computableInPolyTime build_time

theorem generate_time {f : Instance → Outer.Input}
    (hf : ComputableInPolyTime f encInstance Outer.encInput) :
    ComputableInPolyTime (generate f) encInstance encMasks :=
  build_time.comp (g:=fun p : Instance => (mgraphOfInput p.1,f p))
    ((mgraphOfInput_polytime.comp (fst _ _)).prod hf)

theorem batch_time {f : Instance → List Outer.Input}
    (hf : ComputableInPolyTime f encInstance (encList Outer.encInput)) :
    ComputableInPolyTime (batch f) encInstance encMasks := by
  have hs := fst encInstance Outer.encInput
  exact flatMapWithInput (f:=fun p : Instance => build (mgraphOfInput p.1)) hf
    (build_time.comp (g:=fun q : Instance × Outer.Input => (mgraphOfInput q.1.1,q.2))
    ((mgraphOfInput_polytime.comp hs.fst').prod (snd _ _)))

end Poly.Outer.Direct
