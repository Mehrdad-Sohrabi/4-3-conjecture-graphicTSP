import Gap.AdaptiveTriangles
import Gap.Prism

/-! # The arms pair the cubic corners, with no omitted physical vertices -/
noncomputable section
namespace Gap.Adaptive.TwoRings
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {p a x y i j b c : V} {C : Finset V}

lemma orbit_closed (G : SimpleGraph V) (i : V) : d G (orbit G i) = 0 := by
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro k hk
  exact ite_eq_right fun e => (mem_compl.mp hk)
    (orbit_mem.mpr ((orbit_mem.mp hj).trans e.reachable))

variable (h : TwoRings G p a C F)
include h

lemma partner (hi : i ∈ C) : ∃ j ∈ C, i ≠ j ∧ (G \ F).Reachable i j := by
  let A := orbit (G \ F) i
  have hm : i ∈ A := orbit_mem.mpr .rfl
  by_contra! hn
  have he (j) (hj : j ∈ A.erase i) : (neigh (G \ F) j).card = 2 := by
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    rw [h.arms_degree,ite_eq_right (show j ∉ C from
      fun hc => hn _ hc hne.symm (orbit_mem.mp hj))]
  have hh := degree_sum (G \ F) A
  rw [← sum_erase_add _ _ hm,sum_congr rfl he,sum_const,smul_eq_mul,h.arms_degree,
    ite_eq_left hi,orbit_closed] at hh
  obtain ⟨n,hn⟩ := Lines.internal_even (G \ F) A
  unfold A at *
  omega

lemma touches (i : V) : ∃ j ∈ C, (G \ F).Reachable i j := by
  by_contra! hn
  let A := orbit (G \ F) i
  have hm : i ∈ A := orbit_mem.mpr .rfl
  have hp : p ∉ A := fun he => hn _ h.pc (orbit_mem.mp he)
  have hle := h.base _ _ (mem_univ _) hm _ (mem_univ _) hp
  have hh : d G A = 0 := by
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro k hk
    refine ite_eq_right fun e => (mem_compl.mp hk) (orbit_mem.mpr ((orbit_mem.mp hj).trans ?_))
    exact (show (G \ F).Adj j k from ⟨e,fun hf => hn _ (h.red _ _ hf) (orbit_mem.mp hj)⟩).reachable
  omega

lemma inner {W : (G \ F).Walk i j} (hw : W.IsPath) (hb : b ∈ W.support)
    (hbi : b ≠ i) (hbj : b ≠ j) :
    b ∉ C ∧ ∀ c, (G \ F).Adj b c → c ∈ W.support := by
  obtain ⟨k,hk,hk'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hb
  have hlt : k < W.length := lt_of_le_of_ne hk' (by rintro rfl; simp [hbj.symm] at hk)
  have hpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl;simp [hbi.symm] at hk)
  have ha : (G \ F).Adj b (W.getVert (k-1)) := by
    have hh := (W.adj_getVert_succ (i:=k-1) (by omega)).symm
    rwa [Nat.sub_add_cancel hpos,hk] at hh
  have hd : (G \ F).Adj b (W.getVert (k+1)) := hk ▸ W.adj_getVert_succ hlt
  have hne : W.getVert (k-1) ≠ W.getVert (k+1) := fun he =>
    (show k-1 ≠ k+1 by omega) (hw.getVert_injOn (show k-1 ≤ W.length by omega) hlt he)
  have hn : b ∉ C := fun hm => hne (h.unique hm ha hd)
  have eq : neigh (G \ F) b = {W.getVert (k-1),W.getVert (k+1)} :=
    (eq_of_subset_of_card_le (insert_subset (mem_neigh.mpr ha) (singleton_subset_iff.mpr
      (mem_neigh.mpr hd))) (by rw [card_pair hne,h.arms_degree,ite_eq_right hn])).symm
  refine ⟨hn,?_⟩
  intro c hc
  have hm := mem_neigh.mpr hc
  rw [eq,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl <;> exact W.getVert_mem_support _

lemma whole (hi : i ∈ C) (hj : j ∈ C) (hne : i ≠ j) {W : (G \ F).Walk i j}
    (hw : W.IsPath) (b : V) : b ∈ W.support ↔ (G \ F).Reachable i b := by
  have hpos : 0 < W.length := Nat.pos_of_ne_zero fun he => hne (by
    have := W.getVert_length
    rwa [he,W.getVert_zero] at this)
  refine ⟨fun hm => SimpleGraph.Walk.reachable_of_mem_support W.start_mem_support hm,?_⟩
  intro hr
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact W.start_mem_support
  | @tail b c _ he ih =>
    by_cases hbi : b = i
    · subst b
      have hf := W.adj_getVert_succ hpos
      rw [W.getVert_zero] at hf
      rw [h.unique hi he hf];exact W.getVert_mem_support _
    by_cases hbj : b = j
    · subst b
      have hf := (W.adj_getVert_succ (i:=W.length-1) (by omega)).symm
      rw [Nat.sub_add_cancel hpos,W.getVert_length] at hf
      rw [h.unique hj he hf];exact W.getVert_mem_support _
    exact (h.inner hw ih hbi hbj).2 c he

lemma only (hi : i ∈ C) (hj : j ∈ C) (hne : i ≠ j) (hr : (G \ F).Reachable i j)
    (hb : b ∈ C) (hb' : (G \ F).Reachable i b) : b = i ∨ b = j := by
  obtain ⟨W,hW⟩ := hr.exists_isPath
  by_contra! hn
  exact (h.inner hW ((h.whole hi hj hne hW _).mpr hb') hn.1 hn.2).1 hb

lemma walk (hi : i ∈ C) (hj : j ∈ C) (hne : i ≠ j) (hr : (G \ F).Reachable i j) :
    ∃ W : G.Walk i j, W.support.Nodup ∧ ∀ b, b ∈ W.support ↔ (G \ F).Reachable i b := by
  obtain ⟨W,hW⟩ := hr.exists_isPath
  have hs : (G \ F) ≤ G := fun _ _ he => he.1
  have hh : (W.mapLe hs).support = W.support := by simp [SimpleGraph.Walk.mapLe]
  exact ⟨W.mapLe hs,by rw [hh];exact hW.support_nodup,by rw [hh];exact h.whole hi hj hne hW⟩

end Gap.Adaptive.TwoRings
