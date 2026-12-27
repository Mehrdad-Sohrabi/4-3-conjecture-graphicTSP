import Poly.ForceSpec
import Gap.AdaptiveDisjoint

/-! # Selecting a matching for two disjoint induced rims -/
namespace Poly.Spare
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Matching Turing.MultiTapeTM ComputableInPolyTime
open Gap.Adaptive
abbrev Job := MGraph × ℕ × List ℕ × List ℕ
abbrev encJob := encPair encMGraph (encPair encUnary Force.encCons)

def tests (G : MGraph) : List Force.Constraints :=
  let d := List.range G.edges.length
  d.flatMap fun i => d.flatMap fun j => d.flatMap fun k => d.map fun l => ([i,k],[j,l])

def search (G : MGraph) := (tests G).map (fun c => Force.call (G,c))

def spares (G : MGraph) (b : ℕ) (s : List ℕ) :=
  (List.range G.edges.length).filter fun i =>
    i != b && s.contains (G.endsN i).1 != s.contains (G.endsN i).2

def check (G : MGraph) (b : ℕ) (s : List ℕ) (x : List Bool) : Bool :=
  (spares G b s).any (fun i => getDB x i) &&
  (spares G b s).any (fun i => !getDB x i)

def pool (p : Job) := (search p.1).filter fun x =>
  check p.1 p.2.1 p.2.2.1 x && check p.1 p.2.1 p.2.2.2 x

def pick (p : Job) : List Bool := (pool p).headD []

theorem tests_length (G : MGraph) : (tests G).length = G.edges.length^4 := by
  simp [tests,List.length_flatMap,show ∀ n : ℕ, n^4 = n*(n*(n*n)) by intro n; ring]

theorem tests_time : ComputableInPolyTime tests encMGraph (encList Force.encCons) := by
  unfold tests Force.encCons
  polytime

theorem search_time : ComputableInPolyTime search encMGraph (encList encBoolList) :=
  mapWithInput tests_time Force.call_time

variable {α : Type} {enc : α ↪ List Bool} {f : α → MGraph} {g : α → ℕ}
  {s : α → List ℕ} {x : α → List Bool}

@[fun_prop] theorem spares_time (hf : ComputableInPolyTime f enc encMGraph)
    (hg : ComputableInPolyTime g enc encUnary)
    (hs : ComputableInPolyTime s enc (encList encUnary)) :
    ComputableInPolyTime (fun a => spares (f a) (g a) (s a)) enc (encList encUnary) := by
  unfold spares
  polytime

@[fun_prop] theorem check_time (hf : ComputableInPolyTime f enc encMGraph)
    (hg : ComputableInPolyTime g enc encUnary)
    (hs : ComputableInPolyTime s enc (encList encUnary))
    (hx : ComputableInPolyTime x enc encBoolList) :
    ComputableInPolyTime (fun a => check (f a) (g a) (s a) (x a)) enc encBool := by
  unfold check
  polytime

theorem pick_time : ComputableInPolyTime pick encJob encBoolList := by
  have h := search_time.comp (fst encMGraph (encPair encUnary Force.encCons))
  unfold pick pool
  refine headD' [] (filterWithInput h ?_)
  unfold encJob Force.encCons
  polytime

theorem pick_machine : RunsInPolyTime encJob encBoolList pick :=
  runsInPolyTime_of_computableInPolyTime pick_time

end Poly.Spare
