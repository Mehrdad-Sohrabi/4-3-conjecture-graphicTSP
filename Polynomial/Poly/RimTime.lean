import Poly.Rim
namespace Poly.Rim
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.PolyTime.Bfs Turing.MultiTapeTM ComputableInPolyTime
variable {α : Type} {input : α ↪ List Bool} {f : α → MGraph} {g k : α → ℕ} {h : α → List ℕ}

@[fun_prop] theorem permitted_time (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun x => permitted (f x) (g x) (h x)) input (encList encBool) := by
  unfold permitted
  polytime

@[fun_prop] theorem route_time (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun x => route (f x) (g x) (h x)) input encBool := by
  unfold route
  polytime

@[fun_prop] theorem touch_time (hf : ComputableInPolyTime f input encMGraph)
    (hh : ComputableInPolyTime h input (encList encUnary))
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun x => touch (f x) (h x) (k x)) input encBool := by
  unfold touch
  polytime

@[fun_prop] theorem cand_time (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun x => candidates (f x) (g x) (h x)) input (encList encUnary) := by
  unfold candidates
  polytime

theorem step_time : ComputableInPolyTime (fun p : Input => step p.1 p.2)
    encIn (encList encUnary) := by
  unfold step encIn
  polytime

theorem grow_time : ComputableInPolyTime grow encIn (encList encUnary) := by
  have hp := fst (encPair encMGraph encUnary) (encList encUnary)
  have hc : ComputableInPolyTime (fun p : Input => p.1.1.verts.length) encIn encUnary := by
    unfold encIn
    polytime
  have hi : ComputableInPolyTime (fun p : Input => p.1.1.verts.filter fun i => p.2.contains i)
      encIn (encList encUnary) := by
    unfold encIn
    polytime
  refine iterate_bounded (step := step) hp hc hi step_time
    (fun p _ d => d.Sublist p.1.1.verts) (fun _ => List.filter_sublist) ?_ 1 1 ?_
  · intro p i d h hd
    simp only [step]
    split
    · exact hd
    exact List.filter_sublist
  intro p i d h hd
  have h1 := Prune.length_encList_le_of_sublist encUnary hd
  have h2 := length_encList_verts_le p.1.1
  have h3 := length_le_encPair_left encMGraph encUnary p.1
  have h4 := length_le_encPair_left (encPair encMGraph encUnary) (encList encUnary) p
  simp only [pow_one,one_mul]
  exact h1.trans (h2.trans (h3.trans (h4.trans (Nat.le_succ _))))

theorem rim_time : ComputableInPolyTime rim encIn (encList encUnary) := by
  have := grow_time
  unfold rim encIn
  polytime

theorem rim_machine : RunsInPolyTime encIn (encList encUnary) rim :=
  runsInPolyTime_of_computableInPolyTime rim_time

end Poly.Rim
