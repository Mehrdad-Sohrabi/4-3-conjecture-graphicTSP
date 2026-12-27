import Poly.SlimSolveNearCost

/-! # One degree-two vertex suffices for the full cubic credit

After suppressing one vertex there may be a parallel pair. Every such
pair uses the new edge. On the side of a two-edge cut that avoids a
fixed end of that edge, minimal shores are therefore large.
-/
namespace Poly.Slim.Near
open GraphicTSP GraphicTSP.Matching Poly.Cut Finset

variable {G : MGraph} {A : Finset ℕ} {v : ℕ}

theorem no_small_shore (w : G.IsSimple) (hc : ∀ i ∈ A, G.deg i = 3)
    (he : (delta G A).card = 2) (hl : 2 ≤ A.card) : 3 ≤ A.card := by
  by_contra! hh
  have hi := two_internal w (show A.card = 2 by omega)
  have hd := sum_degIn w.1.fst_ne_snd (fun _ => True) A
  rw [sum_congr rfl (fun i h => (degIn_true i).trans (hc i h)),sum_const,smul_eq_mul] at hd
  have hδ : (univ.filter fun e : G.Edge => True ∧ ((G.ends e).1 ∈ A ↔ (G.ends e).2 ∉ A)) =
      delta G A := by
    ext e
    simp only [mem_filter,boundary,mem_univ]
    tauto
  have hp : A.card * 3 = 2 * (univ.filter fun e : G.Edge =>
      True ∧ (G.ends e).1 ∈ A ∧ (G.ends e).2 ∈ A).card + (delta G A).card := by
    rw [← hδ]
    rw [hd]
    apply congrArg₂ (· + ·)
    · apply congrArg (2 * ·)
      apply congrArg Finset.card
      ext e
      simp only [mem_filter]
    apply congrArg Finset.card
    ext e
    simp only [mem_filter]
  omega

theorem one_smooth (w : G.IsSimple) (hn : 4 ≤ G.card) (s : Suppress.Smooth G [] v)
    (hk : Kernel (Suppress.erase G v)) : ∃ X, Block (Suppress.erase G v) X := by
  let H := Suppress.erase G v
  by_cases hh : Strong H 3
  · have h : H.card + 1 = G.card := s.card w.1
    exact ⟨_,strong_block hk (show 3 ≤ H.card by omega) hh⟩
  unfold Strong at hh
  push Not at hh
  obtain ⟨A,ha,ht⟩ := hh
  have hu := hk.strong A ha
  have he : (delta H A).card = 2 := by change 2 ≤ (delta H A).card at hu; omega
  obtain ⟨x,y,hp,_⟩ := pair_shape s.pair false
  have side {T : Finset ℕ} (ht : Proper H T) (he : (delta H T).card = 2) (hx : x ∉ T) :
      ∃ X, Block H X := by
    suffices hr : ∀ Y ⊆ T, Proper H Y → (delta H Y).card = 2 → 3 ≤ Y.card by
      obtain ⟨X,_,hX⟩ := block_inside hk ht he hr
      exact ⟨X,hX⟩
    intro Y hy hy' hc
    have hl := pair_large hk hy' hc
    have hu : (delta H Y).card = (delta G Y).card :=
      s.direct hp hy'.1 (fun h => hx (hy h.1))
    refine no_small_shore w ?_ (hu.symm.trans hc) hl
    intro i hi
    have hi' := List.mem_toFinset.mp (hy'.1 hi)
    exact (s.retain_degree w.1 hi').symm.trans (hk.cubic i hi')
  by_cases hx : x ∈ A
  · exact side (opposite ha) ((congrArg Finset.card (complement hk.wf _)).trans he)
      (fun h => (mem_sdiff.mp h).2 hx)
  exact side ha he hx

/-- Graphs with at most one vertex of degree two and all others cubic. -/
def Almost (G : MGraph) : Prop :=
  ∃ v, ∀ i ∈ G.verts, G.deg i = 3 ∨ (i = v ∧ G.deg i = 2)

theorem almost_block (w : G.IsSimple) (hn : 4 ≤ G.card) (hb : G.IsBridgeless)
    (h : Almost G) : ∃ X, Block (Suppress.core G []) X := by
  obtain ⟨v,h⟩ := h
  have hd : LowDegree G := by
    intro i hi
    rcases h i hi with h|⟨_,h⟩ <;> omega
  have hx : ∃ i ∈ G.verts, G.deg i = 3 := by
    by_contra! he
    have hl : G.verts.toFinset ⊆ {v} := fun i hi =>
      mem_singleton.mpr (((h i (List.mem_toFinset.mp hi)).resolve_left
        (he i (List.mem_toFinset.mp hi))).1)
    have hh := card_le_card hl
    rw [List.toFinset_card_of_nodup w.1.nodup,card_singleton] at hh
    exact (not_le_of_gt hn) (le_trans hh (by decide))
  have hk := Suppress.cubic_core w.1 hb hd hx
  let P : MGraph → Prop := fun H => H = G ∨
    ∃ i, Suppress.Smooth G [] i ∧ H = Suppress.erase G i
  have hp : P (Suppress.core G []) := by
    apply Suppress.preserve (P:=P) (.inl rfl)
    intro J j hj sj
    rcases hj with rfl|⟨i,si,rfl⟩
    · exact .inr ⟨j,sj,rfl⟩
    obtain ⟨hm,hne⟩ := si.mem_erase.mp sj.mem
    have hi : i = v := ((h i si.mem).resolve_left (by rw [si.removed w.1];decide)).1
    have hd' := sj.removed (si.good w.1)
    rw [si.retain_degree w.1 sj.mem] at hd'
    have hj' : j = v := ((h j hm).resolve_left (by omega)).1
    exact (hne (hj'.trans hi.symm)).elim
  rcases hp with he|⟨i,si,he⟩
  · rw [he] at hk ⊢
    exact simple_block hk w hn
  rw [he] at hk ⊢
  exact one_smooth w hn si hk

theorem almost_suitable (w : G.IsSimple) (hn : 4 ≤ G.card) (hb : G.IsBridgeless)
    (h : Almost G) (L : ℝ) : Suitable G L := by
  refine ⟨hb,?_,.inr (.inr (.inl (almost_block w hn hb h)))⟩
  obtain ⟨v,h⟩ := h
  intro i hi
  rcases h i hi with h|⟨_,h⟩ <;> omega

end Poly.Slim.Near
