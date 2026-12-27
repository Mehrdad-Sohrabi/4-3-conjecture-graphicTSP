import Poly.Relabel

/-! Relabelling preserves every cut sum and the total objective. Thus
each projected local LP is a valid upper bound on the optimum of the
graph that is sent to the cover machine. -/
namespace Poly.Block
open GraphicTSP Finset Gap

section
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {R : Type} [AddCommMonoid R]

theorem relabel_cut (e : W ≃ V) (x : V → V → R) (S : Finset W) :
    cut (fun i j => x (e i) (e j)) S = cut x (S.map e.toEmbedding) := by
  have he : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp
  rw [cut,cut,he]
  simp only [sum_map,Equiv.coe_toEmbedding]

omit [DecidableEq V] [DecidableEq W] in
theorem relabel_proper (e : W ≃ V) {S : Finset W} (h : S ≠ univ) :
    S.map e.toEmbedding ≠ univ := by
  intro he
  apply h
  apply eq_univ_of_forall
  intro i
  obtain ⟨j,hj,hi⟩ := mem_map.mp (show e i ∈ S.map e.toEmbedding by rw [he]; simp)
  exact (e.injective hi) ▸ hj

omit [DecidableEq V] [DecidableEq W] in
theorem relabel_total (e : W ≃ V) (x : V → V → R) :
    (∑ i, deg (fun i j => x (e i) (e j)) i) = ∑ i, deg x i := by
  have hd (i : W) : deg (fun i j => x (e i) (e j)) i = deg x (e i) :=
    e.sum_comp (x (e i))
  simp only [hd,e.sum_comp (deg x)]

end

namespace Chart
variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} (L : Chart G b) {w : ℕ → ℝ}

noncomputable def labelledMatrix (w : ℕ → ℝ) (i j : Fin b.2.1.length) :=
  L.matrix w (L.namesAt i) (L.namesAt j)

theorem labelled_feasible (h : LocalLP (ofSimpleGraph G) b w) :
    Feasible L.labelled (L.labelledMatrix w) := by
  have hx := L.feasible h
  refine ⟨fun i j => hx.symm _ _,fun i j => hx.nonneg _ _,
    fun i j hij => hx.supp _ _ hij,?_⟩
  intro S hs hn
  unfold labelledMatrix
  rw [relabel_cut]
  exact hx.cuts _ hs.map (relabel_proper _ hn)

theorem labelled_price (w : ℕ → ℝ) :
    cost (L.labelledMatrix w) = (b.2.2.map w).sum := by
  unfold labelledMatrix
  rw [← L.price,cost,cost,relabel_total]

theorem lp_bound (h : LocalLP (ofSimpleGraph G) b w) :
    LP L.labelled ≤ (b.2.2.map w).sum :=
  (L.labelled_feasible h).LP_le.trans_eq (L.labelled_price w)

end Chart
end Poly.Block
