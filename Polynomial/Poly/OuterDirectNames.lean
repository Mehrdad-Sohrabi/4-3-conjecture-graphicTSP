import Poly.OuterDirectLayout

/-! # Selecting every non-singleton piece from the recorded packing -/

namespace Poly.Outer.Direct
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Contraction
open Poly.Layout Poly.Block.Matrix
open Turing.MultiTapeTM ComputableInPolyTime

def circuits (d : Trim.Record) :=
  (pieces d).filter fun k => decide (1 < (Trim.row (fibers d) k).length)

def expand (f : Instance → List Outer.Input) (p : Instance) : List Script :=
  (f p).map fun z => (z,circuits p.2)

theorem circuits_time : ComputableInPolyTime circuits Trim.ERecord (encList encUnary) := by
  unfold circuits
  polytime

theorem expand_time {f : Instance → List Outer.Input}
    (hf : ComputableInPolyTime f encInstance (encList Outer.encInput)) :
    ComputableInPolyTime (expand f) encInstance (encList encScript) :=
  mapWithInput (f:=fun p : Instance => fun z => (z,circuits p.2)) hf
    ((snd encInstance Outer.encInput).prod (circuits_time.comp (fst encInstance Outer.encInput).snd'))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Trim.Record}

theorem circuit_mem (h : Trim.Recorded d C) (k : C.Piece) :
    Layout.name d C k ∈ circuits d ↔ 1 < (fiber k).card := by
  obtain ⟨hv,he⟩ := Layout.cell h k
  rw [circuits,List.mem_filter,decide_eq_true_eq,← hv.card,he,and_iff_right (name_mem h k)]

end Poly.Outer.Direct
