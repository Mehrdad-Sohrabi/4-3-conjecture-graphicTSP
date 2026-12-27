import GraphicTSP.Found.Join.Inflate
import GraphicTSP.Found.Join.Defs
import GraphicTSP.Found.Matching.TruncPolyTime
import Poly.CoupleSourceCore

/-! # A uniform even-set machine for arbitrary bridgeless multigraphs

At a vertex of degree d create a cycle on its d incidence ports. Original
edges retain their positions in the new edge list. Run the uniform
matching algorithm on the cubic inflation, complement, and project
the rows to the original edge positions. Empty edge lists are handled
by one deterministic row.
-/

namespace Poly.Outer
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Matching GraphicTSP.TwoThirds
open Poly.Coupling Poly.Coupling.Stack Poly.Coupling.Stack.Bits Poly.Matching.Graph
open Turing.MultiTapeTM ComputableInPolyTime

theorem indexed (l : List ℕ) : cyc l = (List.range l.length).map
    (fun i => (l.getD i 0,l.getD ((i+1)%l.length) 0)) := by
  apply List.ext_getElem
  · simp [length_cyc]
  intro i hi _
  have hi' : i < l.length := by rwa [length_cyc] at hi
  have hj : (i+1)%l.length < l.length := Nat.mod_lt _ (by omega)
  simp [cyc,List.getElem_zip,List.getElem_rotate,List.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem hj]

theorem cyc_time : ComputableInPolyTime cyc (encList encUnary) encEdges := by
  simp_rw [funext indexed]
  polytime

theorem inflate_time : ComputableInPolyTime inflate encMGraph encMGraph := by
  have hc : ComputableInPolyTime cycleEdges encMGraph encEdges :=
    flatMapWithInput (GraphicTSP.Matching.verts' id') (cyc_time.comp portsAt_polytime)
  unfold inflate
  exact GraphicTSP.Matching.mk' ports_polytime ((listAppend (encPair encUnary encUnary)).comp
    (portEdges_polytime.prod hc))

def indices (G : MGraph) := List.range G.edges.length

def project (G : MGraph) (p : Law Bits.Vector) := p.map (Bits.read (indices G))

def vacant : Law Bits.Vector := ⟨1,[⟨[],1⟩]⟩

def law (G : MGraph) :=
  if G.edges.isEmpty then vacant else project G (uniformFactors (inflate G))

theorem indices_time : ComputableInPolyTime indices encMGraph I := by
  unfold indices I
  polytime

theorem project_time (f : MGraph → Law Bits.Vector)
    (hf : ComputableInPolyTime f encMGraph (Machine.encLaw E)) :
    ComputableInPolyTime (fun G => project G (f G)) encMGraph (Machine.encLaw E) := by
  have h := Machine.law_parts.comp hf
  exact Machine.law_make.comp (h.fst'.prod (mapWithInput h.snd'
    (Machine.make_time (read_time.comp
      ((indices_time.comp (fst _ _)).prod (Machine.value_time (snd _ _))))
      (Machine.mass_time (snd _ _)))))

theorem law_time : ComputableInPolyTime law encMGraph (Machine.encLaw E) :=
  ComputableInPolyTime.ite (isEmpty' (GraphicTSP.Matching.edges' id'))
    (const vacant) (project_time _ (uniformFactors_time.comp inflate_time))

theorem machine : RunsInPolyTime encMGraph (Machine.encLaw E) law :=
  runsInPolyTime_of_computableInPolyTime law_time

end Poly.Outer
