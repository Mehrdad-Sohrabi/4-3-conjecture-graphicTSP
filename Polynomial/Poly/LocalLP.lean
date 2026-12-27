import Poly.BlockCapacity
import Poly.LocalGraph

namespace Poly.Block.Chart
open GraphicTSP Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} {w : ℕ → ℝ} (L : Chart G b)

def matrix (w : ℕ → ℝ) (u v : Verts b) :=
  ∑ e : Indices b, if (L.src e = u ∧ L.dst e = v) ∨ (L.src e = v ∧ L.dst e = u)
    then w e.val else 0

theorem matrix_symm (w : ℕ → ℝ) (u v : Verts b) : L.matrix w u v = L.matrix w v u := by
  apply sum_congr rfl
  intro e _
  exact if_congr or_comm rfl rfl

theorem matrix_supp (w : ℕ → ℝ) (u v : Verts b) (h : ¬L.host.Adj u v) : L.matrix w u v = 0 :=
  sum_eq_zero fun e _ => ite_eq_right (fun h' => h ⟨e,h'⟩)

theorem exact_entry (w : ℕ → ℝ) (e : Indices b) :
    L.matrix w (L.src e) (L.dst e) = w e.val := by
  unfold matrix
  rw [sum_eq_single_of_mem e (mem_univ _)]
  · simp
  intro f _ hne
  exact ite_eq_right (fun h => hne (L.names.unique f e h))

theorem price (w : ℕ → ℝ) : Gap.cost (L.matrix w) = (b.2.2.map w).sum := by
  rw [← L.names.capacity (L.matrix_symm w) (L.matrix_supp w),← List.sum_toFinset _ L.listed,
    ← Finset.sum_attach b.2.2.toFinset]
  simp only [names,exact_entry]
  rfl

theorem cut_eq (w : ℕ → ℝ) (U : Finset (Verts b)) :
    Gap.cut (L.matrix w) U =
      (b.2.2.map (amount (ofSimpleGraph G) (fun i => ∃ u ∈ U, u.val = i) w)).sum := by
  let p (i : ℕ) := ∃ u ∈ U, u.val = i
  have hp (u : Verts b) : p u.val ↔ u ∈ U := by
    exact ⟨fun ⟨v,hv,he⟩ => (Subtype.ext he : v = u) ▸ hv,fun hu => ⟨u,hu,rfl⟩⟩
  rw [Gap.cut]
  simp only [matrix]
  simp_rw [sum_comm (s:=Uᶜ) (t:=univ)]
  rw [sum_comm,← List.sum_toFinset _ L.listed,← Finset.sum_attach b.2.2.toFinset]
  refine sum_congr (show (univ : Finset (Indices b)) = b.2.2.toFinset.attach from rfl) ?_
  intro e _
  trans (if L.src e ∈ U ↔ L.dst e ∈ U then (0:ℝ) else w e.val)
  swap
  · unfold amount
    have h₁ := iff_congr (hp (L.src e)).symm (hp (L.dst e)).symm
    split_ifs with hi hj hj
    · rfl
    · exact (hj (h₁.mp hi)).elim
    · exact (hi (h₁.mpr hj)).elim
    · rfl
  have hl (i j : Verts b) (hi : i ∈ U) (hj : j ∈ Uᶜ) :
      (if (L.src e = i ∧ L.dst e = j) ∨ (L.src e = j ∧ L.dst e = i)
        then w e.val else 0) =
      (if i = L.src e then if j = L.dst e then w e.val else 0 else 0) +
      (if i = L.dst e then if j = L.src e then w e.val else 0 else 0) := by
    have hn : i ≠ j := fun he => mem_compl.mp hj (he ▸ hi)
    split_ifs <;> grind
  rw [sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => hl i j hi hj))]
  simp [sum_add_distrib]
  split_ifs <;> simp_all

end
end Poly.Block.Chart
