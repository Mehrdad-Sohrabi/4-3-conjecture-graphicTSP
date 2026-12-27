import Poly.RimSearch

/-! Choose the first incident label admitting a detour, then run the
growth routine. The second argument in the graph-number pair is the
prescribed vertex. Vertices in the list are to be avoided.
-/
namespace Poly.Rim
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

def choices (G : MGraph) (z : ℕ) (d : List ℕ) :=
  (List.range G.edges.length).filter fun a =>
    ((G.endsN a).1 == z || (G.endsN a).2 == z) && route G a d

def start (x : Input) : Input :=
  ((x.1.1,(choices x.1.1 x.1.2 x.2).headD 0),x.2)

def solve (x : Input) := rim (start x)

theorem start_time : ComputableInPolyTime start encIn encIn := by
  unfold start choices encIn
  polytime

theorem solve_time : ComputableInPolyTime solve encIn (encList encUnary) :=
  rim_time.comp start_time

theorem solve_machine : RunsInPolyTime encIn (encList encUnary) solve :=
  runsInPolyTime_of_computableInPolyTime solve_time

variable {G : MGraph} {z : ℕ} {d : List ℕ}

theorem mem_choices (a : G.Edge) : a.val ∈ choices G z d ↔
    G.Incident a z ∧ route G a.val d := by
  simp [choices,MGraph.endsN_eq a.isLt,MGraph.Incident,a.isLt]

theorem chosen (h : ∃ a : G.Edge, G.Incident a z ∧ route G a.val d) :
    ∃ a : G.Edge, start ((G,z),d) = ((G,a.val),d) ∧ G.Incident a z ∧ route G a.val d := by
  obtain ⟨a,ha⟩ := h
  have hm := (mem_choices a).mpr ha
  have hk : (choices G z d).headD 0 ∈ choices G z d := by
    cases he : choices G z d with
    | nil => simp [he] at hm
    | cons i is => simp
  let b : G.Edge := ⟨_,List.mem_range.mp (List.mem_filter.mp hk).1⟩
  exact ⟨b,rfl,(mem_choices b).mp hk⟩

end Poly.Rim
