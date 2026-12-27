import Poly.CutLeaf

/-! # The primitive-kernel certificate used by the matching machine -/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
open Finset
variable {G : MGraph} {A T : Finset ℕ} {S : Ids} {k : ℕ}
open GraphicTSP.Matching

theorem cross_delta (S : Ids) (e : G.Edge) :
    Crosses G S e ↔ e ∈ delta G S.toFinset := by
  simp only [Crosses,boundary,List.mem_toFinset]
  tauto

theorem star_cross (hw : G.WF) (x : ℕ) (e : G.Edge) :
    e ∈ delta G {x} ↔ G.Incident e x := by
  simpa using (cross_delta [x] e).symm.trans (crosses_singleton hw.fst_ne_snd x e)

theorem primitive (h : Kernel G) (hn : options G = []) : Gap.Adaptive.Primitive G := by
  refine ⟨h.wf,h.cubic,?_⟩
  intro S hS
  have ho := odd_card_crosses_of_isCubic h.wf h.cubic hS
  have hd : (univ.filter (Crosses G S)) = delta G S.toFinset := by
    ext e; simp only [mem_filter,mem_univ,true_and,cross_delta]
  rw [hd] at ho ⊢
  rw [Nat.odd_iff] at ho
  have hs : S.toFinset ⊆ G.verts.toFinset :=
    fun i hi => List.mem_toFinset.mpr (hS.2.1 i (List.mem_toFinset.mp hi))
  have ha : Proper G S.toFinset := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (delta G S.toFinset).card by omega)
    have hc := (boundary e).mp he
    by_cases hl : (G.ends e).1 ∈ S.toFinset
    · exact ⟨hs,⟨_,hl⟩,_,h.wf.snd_mem e,by tauto⟩
    exact ⟨hs,⟨_,show (G.ends e).2 ∈ S.toFinset by tauto⟩,_,h.wf.fst_mem e,hl⟩
  by_cases hlarge : 5 ≤ (delta G S.toFinset).card
  · exact Or.inl hlarge
  have := h.strong _ ha
  right
  rcases terminal h hn ha (by omega) with hl|hr
  · obtain ⟨v,hv⟩ := card_eq_one.mp hl
    refine ⟨v,List.mem_toFinset.mp (hs (hv.symm ▸ mem_singleton_self _)),?_⟩
    intro e
    rw [cross_delta,hv,star_cross h.wf]
  obtain ⟨v,hv⟩ := card_eq_one.mp hr
  have hi := (opposite ha).1 (show v ∈ G.verts.toFinset \ S.toFinset from
    hv.symm ▸ mem_singleton_self _)
  refine ⟨v,List.mem_toFinset.mp hi,?_⟩
  intro e
  rw [cross_delta,← complement h.wf S.toFinset,hv,star_cross h.wf]

theorem first_pair (h : candidates G 2 ≠ []) : pair G (pick G) := by
  have hi : pick G ∈ candidates G 2 := by
    unfold pick options
    cases he : candidates G 2 with
    | nil => contradiction
    | cons a l => simp
  exact beq_iff_eq.mpr (of_decide_eq_true (List.mem_filter.mp hi).2).1

theorem triple_priority (h : Kernel G) (hp : ¬pair G (pick G)) : Strong G 3 :=
  no_pair h (by_contra fun hn => hp (first_pair hn))

end Poly.Cut
