import Poly.KernelLaw
import Poly.CoupleSourceCore

namespace Poly.Kernel
open Finset GraphicTSP Poly.Coupling Poly.Matching.Batch Poly.Matching.Graph
open Poly.Coupling.Source Poly.Coupling.Stack.Bits
variable {J : MGraph} {p : Law Mask}

theorem average (p : Law Mask) (f : Mask → ℕ) :
    ∑ i : Idx p, weight p i * (f (p.cells.get i).value : ℝ) =
      (p.mean (fun x => (f x : ℚ)) : ℝ) := by
  have hw (xs : Rows Mask) : weighted (fun x => (f x : ℚ)) xs = (score f xs : ℚ) := by
    induction xs <;> simp_all [weighted,score]
  rw [real_score,Law.mean,hw]
  push_cast
  rfl

theorem flip (h : LeafSpec J p) (i : Idx p) :
    J.bits (negateMask (p.cells.get i).value) = singles J p i := by
  funext e
  exact negate_bit _ _ (by rw [(h.perfect _ (p.cells.get_mem i)).1]; exact e.isLt)

theorem cycle_average (h : LeafSpec J p) :
    ∑ i : Idx p, weight p i * (J.numClasses (singles J p i) : ℝ) =
    ((complementLaw p).mean (fun x => (cycles J x : ℚ)) : ℝ) := by
  rw [complementLaw,Law.mean_map]
  have hm := average p (fun x => cycles J (negateMask x))
  simp only [cycles,flip h] at hm
  exact hm

theorem size_single (hJ : J.WF) (hc : J.IsCubic) (hn : J.NoBridge)
    (h : LeafSpec J p) (i : Idx p) :
    J.size (J.ind (singles J p i)) = J.card := by
  have hh := leaf_factors hJ hc hn h
  have hm : (⟨negateMask (p.cells.get i).value,(p.cells.get i).mass⟩ : Cell Mask) ∈
      (complementLaw p).cells := List.mem_map.mpr ⟨_,p.cells.get_mem i,rfl⟩
  rw [← flip h i]
  exact factor_size hh _ hm

end Poly.Kernel
