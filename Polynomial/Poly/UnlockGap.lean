import Poly.UnlockPath

/-! # Restoring the one possible missing edge, then replacing a shortcut -/
namespace Poly.Unlock.Shortcut
open Gap Gap.Slots Gap.Adaptive Gap.Shore Gap.Replacement Finset Poly.Coupling
variable {n k : ℕ} {p a x : Fin n} {G : SimpleGraph (Fin n)} {u : ℕ → Fin n}
    {m : Fin n → Fin n → ℕ} (h : Shortcut G p a x u k)
include h

lemma two (i) (hi : i+1 < k) : neigh G (u (i+1)) = {u i,u (i+2)} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_neigh.mpr (h.path.edge i (by omega)).1.symm)
      (singleton_subset_iff.mpr (mem_neigh.mpr (h.path.edge _ hi).1))
  rw [h.thin _ hi,card_pair (h.path.simple _ _ (by omega) (by omega) (by omega))]

lemma propagate (hm : OpenTour G p x m) (he : m p (u 1) % 2 = 0) (i) (hi : i < k) :
    m (u i) (u (i+1)) % 2 = 0 := by
  induction i with
  | zero => rw [h.path.first]; exact he
  | succ i ih =>
    have ho := hm.odd (u (i+1))
    rw [Nat.odd_iff] at ho
    have hn : Gap.deg m (u (i+1)) % 2 ≠ 1 := mt ho.mp
      (not_or.mpr ⟨h.path.away (by omega),h.px _ hi⟩)
    have hd : Gap.deg m (u (i+1)) = m (u i) (u (i+1)) + m (u (i+1)) (u (i+2)) := by
      rw [Gap.deg,← sum_subset (subset_univ (neigh G (u (i+1)))) (by
        intro v _ hv; exact hm.supp _ _ (mt mem_neigh.mpr hv)),h.two i hi,
        sum_pair (h.path.simple _ _ (by omega) (by omega) (by omega)),hm.symm (u (i+1)) (u i)]
    specialize ih (by omega)
    rw [hd] at hn
    clear ho
    change m (u (i+1)) (u (i+2)) % 2 = 0
    omega

lemma missing (hm : OpenTour G p x m) {i j : ℕ} (hij : i < j) (hj : j < k)
    (hi : m (u i) (u (i+1)) = 0) (hj' : m (u j) (u (j+1)) = 0) : False := by
  let S := (Finset.Ico i j).image (fun l => u (l+1))
  have hs : S.Nonempty := ⟨_,mem_image.mpr ⟨i,mem_Ico.mpr ⟨le_rfl,hij⟩,rfl⟩⟩
  have hn : S ≠ univ := by
    intro e
    obtain ⟨l,hl,he⟩ := mem_image.mp (show p ∈ S by rw [e];exact mem_univ _)
    have := mem_Ico.mp hl
    exact h.path.away (by omega : l < k) he
  apply (hm.conn S hs hn).ne'
  apply sum_eq_zero
  intro v hv
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
  obtain ⟨hi',hl'⟩ := mem_Ico.mp hl
  apply sum_eq_zero
  intro w hw
  have hw' := mem_compl.mp hw
  by_cases he : G.Adj (u (l+1)) w
  · have hem := mem_neigh.mpr he
    rw [h.two l (by omega),mem_insert,mem_singleton] at hem
    rcases hem with rfl|rfl
    · by_cases e : l = i
      · subst l;rw [hm.symm,hi]
      exact (hw' (mem_image.mpr ⟨l-1,mem_Ico.mpr ⟨by omega,by omega⟩,by congr 1;omega⟩)).elim
    by_cases e : l+1 = j
    · subst j; exact hj'
    exact (hw' (mem_image.mpr ⟨l+1,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩)).elim
  exact hm.supp _ _ he

lemma gap (hm : OpenTour G p x m) (he : m p (u 1) % 2 = 0) :
    ∃ i < k, ∀ j < k, 2 ≤ link m (u i) (u (i+1)) 2 (u j) (u (j+1)) := by
  have hi : ∃ i < k, ∀ j < k, m (u j) (u (j+1)) = 0 → j = i := by
    by_cases hh : ∃ i < k, m (u i) (u (i+1)) = 0
    · obtain ⟨i,hi,hz⟩ := hh
      refine ⟨i,hi,fun j hj hz' => ?_⟩
      by_contra hn
      rcases lt_or_gt_of_ne hn with h'|h'
      · exact h.missing hm h' hi hz' hz
      exact h.missing hm h' hj hz hz'
    exact ⟨0,by have := h.path.long;omega,fun j hj hz => (hh ⟨j,hj,hz⟩).elim⟩
  obtain ⟨i,hi,hh⟩ := hi
  refine ⟨i,hi,fun j hj => ?_⟩
  by_cases hz : m (u j) (u (j+1)) = 0
  · rw [hh j hj hz]
    simp [link];omega
  have := h.propagate hm he j hj
  rw [link]
  omega

lemma shorten (hm : Tour G m) (he : m p (u 1) % 2 = 0) (hx : 0 < m p x) :
    ∃ b c : Fin n, let t := minus (link (Ring.remove m p x) b c 2) (trail u k)
                   Tour G t ∧ Gap.length t + 2 ≤ Gap.length m := by
  obtain ⟨ho,hl⟩ := Ring.reopen_present h.adj hm hx
  have hk := h.path.long
  have he' : Ring.remove m p x p (u 1) % 2 = 0 := by
    simp [Ring.remove,h.px 1 (by omega),h.adj.ne,he]
  obtain ⟨i,hi,hd⟩ := h.gap ho he'
  have hd' := double_open ho (h.path.edge _ hi).1
  have ht := withdrawArm_spec h.path.simple (by rw [h.path.first,h.last];exact hd') hd (by omega)
  refine ⟨u i,u (i+1),ht.1,?_⟩
  have hw := ht.2
  rw [link_length] at hw
  have : (3:ℝ) ≤ k := by exact_mod_cast hk

  norm_num at hw
  linarith

end Poly.Unlock.Shortcut
