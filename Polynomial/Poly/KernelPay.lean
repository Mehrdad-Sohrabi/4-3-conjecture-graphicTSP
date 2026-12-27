import Poly.KernelAverage
import Poly.KernelConnect
import Poly.KernelNetwork

namespace Poly.Kernel.Direct
open Finset GraphicTSP GraphicTSP.MGraph GraphicTSP.Matching Gap.Adaptive
open Poly.Coupling Poly.Coupling.Physical Poly.Coupling.Source
open scoped Classical
noncomputable section
variable {J : MGraph} {b : J.Edge} {t : V J}

theorem per_row (w : J.WF) {o : O b t} (ho : oriented o) {B : J.Edge → Bool}
    (hm : IsPerfectMatching J (fun e => B e = false)) (hs : J.size (J.ind B) = J.card) :
    (J.card : ℝ) + 2 * J.numClasses B ≤
      o.size Subtype.val B + 2 + (if B b then (1:ℝ) else 0) := by
  let m := mult o B
  have hp := preserves o B
  have hh : 1 ≤ J.card := List.length_pos_iff_exists_mem.mpr ⟨_,w.fst_mem b⟩
  have hconn := connected ho hm
  have hc := necessary_edges w hh m hconn
  have hb := edge_budget (G:=J) m
  have hl : J.numClasses B ≤ J.numClasses (J.oddPart m) := by
    apply classes_mono
    intro e he
    rw [hp] at he
    exact (Bool.and_eq_true _ _ |>.mp he).1
  have heq : J.size (J.ind (J.oddPart m)) + J.ind B b = J.card := by
    have ha : J.ind B b = ∑ e : J.Edge, if b = e then J.ind B b else 0 := by simp
    rw [← hs,MGraph.size,MGraph.size,ha,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e = b
    · subst e; simp [MGraph.ind,m,hp]
    simp [MGraph.ind,m,hp,h,Ne.symm h]
  rw [← size_eq]
  have hnat : J.card + 2 * J.numClasses B ≤ J.size m + 2 + J.ind B b := by omega
  change (J.card : ℝ) + 2 * J.numClasses B ≤ (J.size m : ℝ) + 2 + _
  have he : (J.ind B b : ℝ) = if B b then 1 else 0 := by simp [MGraph.ind]
  rw [← he]
  exact_mod_cast hnat

end
end Poly.Kernel.Direct
