import Poly.OuterValid

/-! # Joint requests after deleting a list of edge positions

The entries of `keep` are the original slots. Index lookup in this
list computes the new position without identifying parallel edges.
-/
namespace Poly.Outer.Pruned
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Matching
open Poly.Coupling Poly.Coupling.Stack
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Task := Outer.Input × List ℕ
abbrev ET := encPair Outer.encInput Bits.I
def keep (G : MGraph) (D : List ℕ) := (indices G).filter fun i => !(D.contains i)
def shrink (G : MGraph) (D : List ℕ) : MGraph :=
  ⟨G.verts,(keep G D).map G.endsN⟩
def adjust (G : MGraph) (D : List ℕ) (R : Table) :=
  R.map fun r => r.map (keep G D).idxOf
def query (p : Task) := (shrink p.1.1 p.2,adjust p.1.1 p.2 p.1.2)
def expand (G : MGraph) (D : List ℕ) (x : List Bool) :=
  (indices G).map fun i => if D.contains i then false else x.getD ((keep G D).idxOf i) false
def run (p : Task) := (Outer.joint (query p)).map (expand p.1.1 p.2)

theorem query_time : ComputableInPolyTime query ET Outer.encInput := by
  unfold query shrink adjust keep indices MGraph.endsN ET Outer.encInput Outer.encTable Bits.I
  polytime

theorem expand_time : ComputableInPolyTime (fun p : Task × List Bool => expand p.1.1.1 p.1.2 p.2)
    (encPair ET Bits.E) Bits.E := by
  unfold expand keep indices ET Outer.encInput Outer.encTable Bits.I Bits.E
  polytime

theorem run_by {p : Task → Law Bits.Vector} (h : ComputableInPolyTime p ET (Machine.encLaw Bits.E)) :
    ComputableInPolyTime (fun i : Task => (p i).map (expand i.1.1 i.2))
      ET (Machine.encLaw Bits.E) := by
  have hp := Machine.law_parts.comp h
  exact Machine.law_make.comp (hp.fst'.prod (mapWithInput hp.snd'
    (Machine.make_time (expand_time.comp
      ((fst _ _).prod (Machine.value_time (snd _ _))))
      (Machine.mass_time (snd _ _)))))

theorem run_time : ComputableInPolyTime run ET (Machine.encLaw Bits.E) :=
  run_by (Outer.joint_time.comp query_time)

end Poly.Outer.Pruned
