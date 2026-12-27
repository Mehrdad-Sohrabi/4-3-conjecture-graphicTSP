import Poly.MatchCompile

/-! # Turing bounds for graph-to-template compilation -/
namespace Poly.Matching.Compiler
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity Poly.Face Poly.Face.Raw Batch

variable {A : Type} {c : A ↪ List Bool}

@[fun_prop] theorem tags_time {g : A → MGraph} (hg : ComputableInPolyTime g c encMGraph) :
    ComputableInPolyTime (fun x => tags (g x)) c (encList keyCode) := by
  unfold tags keyCode
  polytime

@[fun_prop] theorem names_time {g : A → MGraph} (hg : ComputableInPolyTime g c encMGraph) :
    ComputableInPolyTime (fun x => names (g x)) c (encList keyCode) := by
  unfold names virt
  apply listAppend' _ (tags_time hg)
  unfold keyCode
  polytime

@[fun_prop] theorem ind_time {i j : A → Key}
    (hi : ComputableInPolyTime i c keyCode) (hj : ComputableInPolyTime j c keyCode) :
    ComputableInPolyTime (fun x => ind (i x) (j x)) c encIntBin := by
  unfold ind
  simp only [Prod.ext_iff]
  unfold keyCode at *
  polytime

@[fun_prop] theorem single_time {w : A → List Key} {i : A → Key} {z b : A → ℤ}
    (hw : ComputableInPolyTime w c (encList keyCode)) (hi : ComputableInPolyTime i c keyCode)
    (hz : ComputableInPolyTime z c encIntBin) (hb : ComputableInPolyTime b c encIntBin) :
    ComputableInPolyTime (fun x => singleRow (w x) (i x) (z x) (b x)) c encLinearInequality := by
  unfold singleRow
  simp only [Prod.ext_iff]
  unfold keyCode at *
  polytime

@[fun_prop] theorem directed_time {w : A → List Key} {u v : A → ℕ} {i : A → Key}
    (hw : ComputableInPolyTime w c (encList keyCode)) (hu : ComputableInPolyTime u c encUnary)
    (hv : ComputableInPolyTime v c encUnary) (hi : ComputableInPolyTime i c keyCode) :
    ComputableInPolyTime (fun x => directed (w x) (u x) (v x) (i x)) c encLinearInequality := by
  unfold directed virt
  polytime

@[fun_prop] theorem band_time {g : A → MGraph} {r : A → ℕ} {e : A → Key} {b : A → Bool}
    (hg : ComputableInPolyTime g c encMGraph) (hr : ComputableInPolyTime r c encUnary)
    (he : ComputableInPolyTime e c keyCode) (hb : ComputableInPolyTime b c encBool) :
    ComputableInPolyTime (fun x => band (g x) (r x) (e x) (b x)) c encLinearInequality := by
  unfold band link
  polytime

@[fun_prop] theorem system_time {g : A → MGraph} {r s t : A → ℕ}
    (hg : ComputableInPolyTime g c encMGraph) (hr : ComputableInPolyTime r c encUnary)
    (hs : ComputableInPolyTime s c encUnary) (ht : ComputableInPolyTime t c encUnary) :
    ComputableInPolyTime (fun x => system (g x) (r x) (s x) (t x)) c feasibilityInput := by
  unfold system both terminal box virt feasibilityInput LPFeasibility.encSystem
  polytime

theorem compile_time : ComputableInPolyTime compile encMGraph frameCode := by
  unfold compile byName frameCode ep apart maskCode
  polytime

end Poly.Matching.Compiler
