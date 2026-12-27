import Poly.BlockValue
import Poly.LocalLP
import Poly.LocalLift
import Gap.Reduction

/-! # The LP bound on a local optimum
For bounded blocks the time proof uses the BSS exact solver. The
existence result is used only to bound the value it achieves.
-/
namespace Poly.Block
open GraphicTSP Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} {w : ℕ → ℝ}

namespace Chart
variable (L : Chart G b)

theorem feasible (h : LocalLP (ofSimpleGraph G) b w) :
    Gap.Feasible L.host (L.matrix w) := by
  refine ⟨L.matrix_symm w,?_,L.matrix_supp w,?_⟩
  · intro i j
    unfold matrix
    apply sum_nonneg
    intro e _
    split
    · exact h.1 _ (List.mem_toFinset.mp e.property)
    · exact le_rfl
  intro S hne hn
  rw [L.cut_eq]
  obtain ⟨u,hu⟩ := hne
  obtain ⟨v,hv⟩ : ∃ v, v ∉ S := by
    by_contra! h
    exact hn (eq_univ_of_forall h)
  refine h.2 _ ⟨u.val,List.mem_toFinset.mp u.property,u,hu,rfl⟩ ?_
  refine ⟨v.val,List.mem_toFinset.mp v.property,?_⟩
  rintro ⟨z,hz,he⟩
  exact hv ((Subtype.ext he : z = v) ▸ hz)

include L in
theorem exists_local (hb : Gap.BlockBound) (h : LocalLP (ofSimpleGraph G) b w) :
    ∃ m, (ofSimpleGraph G).IsConnOdd m b.2.1 [] ∧
      3 * ((ofSimpleGraph G).size m : ℝ) + save b ≤ 4 * (b.2.2.map w).sum := by
  have hx := L.feasible h
  rw [← L.price w]
  by_cases hbig : 4 ≤ b.2.1.length
  · obtain ⟨t,ht,hc⟩ := Gap.of_blockBound hb (L.order.symm ▸ hbig) hx
    refine ⟨L.embed t,L.embed_odd ht,?_⟩
    rw [L.embed_size ht,save,ite_eq_left hbig]
    linarith
  have main {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
      {y : V → V → ℝ} (hv : 4 ≤ Fintype.card V) (_ : Gap.TwoConnected F)
      (hy : Gap.Feasible F y) (_ : True) :
      ∃ t, Gap.Tour F t ∧ 3 * Gap.length t ≤ 4 * Gap.cost y - 2 := by
    obtain ⟨t,ht,hc⟩ := Gap.of_blockBound hb hv hy
    exact ⟨t,ht,by linarith⟩
  obtain ⟨t,ht,hc,_⟩ := Gap.Blocks.all_orders (fun _ => True) (fun _ _ => trivial)
    main _ L.order L.size hx trivial
  refine ⟨L.embed t,L.embed_odd ht,?_⟩
  rw [L.embed_size ht,save,ite_eq_right hbig]
  linarith

end Chart
end Poly.Block
