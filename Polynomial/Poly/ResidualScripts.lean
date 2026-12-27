import Poly.Residual
import Poly.OuterDirectScripts

/-! # Switching and subcubic routines may be used on different blocks

Only a block still outside the fixed-radius search and the tree
inequality needs a successful installation. Neither that condition
nor the correct installation needs to be recognized by the machine.
-/
namespace Poly.Residual
open GraphicTSP GraphicTSP.Input Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Outer.Direct

def Uncovered (k : ℕ) (f : Instance → List Script) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, Gap.TwoConnected G → 4 ≤ n →
    ¬ Covered k G →
    ∀ C : Gap.Cover G, ∀ d, Trim.Recorded d C →
      ∃ s ∈ f (graphInput G,d), Installed C d s

theorem scripts {k : ℕ} {f : Instance → List Script}
    (hf : ComputableInPolyTime f encInstance (encList encScript)) (h : Uncovered k f) :
    Solves (tour (Matrix.select (both k (Outer.Direct.choices (plans f))))) := by
  refine reduction (choices_time (plans_time hf)) ?_
  intro n G hg hn hbad C d hd
  obtain ⟨s,hs,hh⟩ := h hg hn hbad C d hd
  simp only [Outer.Direct.choices,mgraphOfInput_graphInput]
  exact more (hh.bounds hd) fun _ hy =>
    List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,hy⟩

end Poly.Residual
