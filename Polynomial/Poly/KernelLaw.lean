import Poly.KernelSpec
import Gap.AdaptiveScheme

/-! # Interpreting emitted rows, without resampling

Use positions, not the set of distinct values. Equal bit vectors can occur
with different integer numerators and the distinguished row must stay visible.
-/
namespace Poly.Kernel
open Finset GraphicTSP Poly.Coupling Poly.Matching.Batch Poly.Matching.Graph
variable {G : MGraph} {p : Law Mask}

abbrev Idx (p : Law Mask) := Fin p.cells.length
noncomputable def weight (p : Law Mask) (i : Idx p) : ℝ :=
  ((p.cells.get i).mass : ℝ) / p.den
def singles (G : MGraph) (p : Law Mask) (i : Idx p) (e : G.Edge) : Bool :=
  !((p.cells.get i).value.getD e.val false)

theorem match_eq (G : MGraph) (p : Law Mask) (i : Idx p) :
    (fun e => singles G p i e = false) = G.edgeSet (p.cells.get i).value := by
  funext e
  simp [singles,MGraph.edgeSet]

theorem sum_score (xs : Rows Mask) (f : Mask → ℕ) :
    ∑ i : Fin xs.length, (xs.get i).mass * f (xs.get i).value = score f xs := by
  have h : (xs.map (fun z => z.mass * f z.value)).sum = score f xs := by
    induction xs <;> simp_all [score]
  rw [← h,← List.sum_ofFn]
  conv => rhs; arg 1; rw [← List.ofFn_get xs,List.map_ofFn]
  rfl

theorem real_score (p : Law Mask) (f : Mask → ℕ) :
    ∑ i : Idx p, weight p i * (f (p.cells.get i).value : ℝ) =
    (score f p.cells : ℝ) / p.den := by
  simp only [weight,div_mul_eq_mul_div,← sum_div,← sum_score,Nat.cast_sum,Nat.cast_mul]

theorem adapt (h : LeafSpec G p) :
    Gap.Adaptive.Law G (weight p) (singles G p) := by
  have hd : (p.den : ℝ) ≠ 0 := by exact_mod_cast h.valid.den_pos.ne'
  have hm : ∑ i, weight p i = 1 := by
    have hs := real_score p (fun _ => 1)
    rw [show score (fun _ => 1) p.cells = p.den from h.valid.mass,div_self hd] at hs
    simpa using hs
  refine ⟨fun i => by unfold weight; positivity,hm,?_,?_⟩
  · intro i
    rw [match_eq]
    exact (h.perfect _ (p.cells.get_mem i)).2
  intro e
  have hf : ∑ i, weight p i * (selected e.val (p.cells.get i).value : ℝ) = 1/3 := by
    rw [real_score,div_eq_div_iff hd (by norm_num),one_mul,mul_comm]
    exact_mod_cast h.third e
  have ht : (∑ i, if singles G p i e then weight p i else 0) +
      (∑ i, weight p i * (selected e.val (p.cells.get i).value : ℝ)) = ∑ i, weight p i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases he : (p.cells.get i).value.getD e.val false <;> simp only [selected,singles,he] <;> simp
  linarith

theorem strong_row_index {S T : Finset ℕ} {b : G.Edge} (h : LeafSpec G p)
    (hs : StrongRow G b S T p) :
    ∃ i, weight p i = 1/6 ∧
      Gap.Adaptive.MixedBoundary S b (fun e => singles G p i e = false) ∧
      Gap.Adaptive.MixedBoundary T b (fun e => singles G p i e = false) := by
  obtain ⟨y,hy,hw,hm⟩ := hs
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
  refine ⟨i,?_,by rw [match_eq]; exact hm⟩
  have hd : (p.den : ℝ) ≠ 0 := by exact_mod_cast h.valid.den_pos.ne'
  rw [weight,div_eq_div_iff hd (by norm_num),one_mul,mul_comm]
  exact_mod_cast hw

end Poly.Kernel
