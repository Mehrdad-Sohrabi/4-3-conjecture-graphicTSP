import Poly.CutRun

/-! # A sufficient condition for a positive credit

Three vertices which no two-edge cut separates survive together through
every binary split. A triple cut produces two three-edge-connected kernels.
-/

namespace Poly.Cut
open GraphicTSP Finset
variable {G : MGraph} {S : Ids} {X : Finset ℕ} {b : Bool}

structure Block (G : MGraph) (X : Finset ℕ) : Prop where
  large : 3 ≤ X.card
  sub : X ⊆ G.verts.toFinset
  bound : ∀ A : Finset ℕ, ∀ x ∈ X, ∀ y ∈ X, x ∈ A → y ∉ A → 3 ≤ (delta G A).card

theorem Block.choose (h : Block G X) (hp : pair G S) :
    ∃ b, X ⊆ Uset G S b := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by have := h.large;omega)
  have hh : (delta G S.toFinset).card = 2 := (cuts_size G S).symm.trans (beq_iff_eq.mp hp)
  refine ⟨S.contains x,fun y hy => in_U.mpr ⟨List.mem_toFinset.mp (h.sub hy),?_⟩⟩
  by_cases h₁ : x ∈ S <;> by_cases h₂ : y ∈ S
  · simp [h₁,h₂]
  · have := h.bound S.toFinset x hx y hy (by simpa) (by simpa)
    omega
  · have := h.bound S.toFinset y hy x hx (by simpa) (by simpa)
    omega
  simp [h₁,h₂]

theorem Block.keep (h : Block G X) (hw : Kernel G) (hs : Split G S) (hp : pair G S)
    (hx : X ⊆ Uset G S b) : Block (child G S b) X := by
  refine ⟨h.large,fun i hi => List.mem_toFinset.mpr (child_mem.mpr (.inl (hx hi))),?_⟩
  intro A x hi y hj ha hb
  have he : (child G S b).verts.toFinset = Uset G S b := by
    ext v
    simp only [List.mem_toFinset,child_mem,hp,not_true_eq_false,false_and,or_false]
  have hw' := child_wf hw hs b
  have ha' : (delta (child G S b) A).card =
      (delta (child G S b) (Uset G S b \ (Uset G S b \ A))).card := by
    rw [← he,complement hw',complement hw']
  obtain ⟨u,v,hu,_⟩ := pair_shape hp b
  by_cases h₁ : u ∈ A
  · rw [← complement hw' A,he,shift hs sdiff_subset]
    · exact h.bound _ y hj x hi (mem_sdiff.mpr ⟨hx hj,hb⟩) (fun hh => (mem_sdiff.mp hh).2 ha)
    intro r t ht hr _
    rw [hu] at ht
    simp only [List.cons.injEq] at ht
    exact (mem_sdiff.mp hr).2 (ht.1 ▸ h₁)
  rw [ha',shift hs sdiff_subset]
  · exact h.bound _ x hi y hj
      (mem_sdiff.mpr ⟨hx hi,fun hh => (mem_sdiff.mp hh).2 ha⟩)
      (fun hh => (mem_sdiff.mp hh).2 (mem_sdiff.mpr ⟨hx hj,hb⟩))
  intro r t ht hr _
  rw [hu] at ht
  simp only [List.cons.injEq] at ht
  exact (mem_sdiff.mp hr).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hr).1,ht.1 ▸ h₁⟩)

theorem strong_block (h : Kernel G) (hc : 3 ≤ G.card) (ht : Strong G 3) :
    Block G G.verts.toFinset := by
  refine ⟨by rw [List.toFinset_card_of_nodup h.wf.nodup];exact hc,Subset.rfl,?_⟩
  intro A x hi y hj ha hb
  rw [← complement h.wf A]
  exact ht _ ⟨sdiff_subset,⟨y,mem_sdiff.mpr ⟨hj,hb⟩⟩,x,List.mem_toFinset.mp hi,
    fun hx => (mem_sdiff.mp hx).2 ha⟩


theorem positive (h : Kernel G) (hx : Block G X) (k : ℕ) (hk : G.card ≤ k) :
    0 < largeCount (build G k) := by
  induction k generalizing G X with
  | zero => have := h.order;omega
  | succ k ih =>
    by_cases hn : options G = []
    · have hi := card_le_card hx.sub
      rw [List.toFinset_card_of_nodup h.wf.nodup] at hi
      have hc : G.card ≠ 2 := by have := hx.large;unfold MGraph.card;omega
      simp [stop hn,largeCount,job,hc]
    rw [branch hn,plus]
    have hp := picked hn
    have key (b : Bool) {Y : Finset ℕ} (hy : Block (child G (pick G) b) Y) :
        0 < largeCount (build (child G (pick G) b) k) :=
      ih (child_kernel h hp b) hy (Nat.le_of_lt_succ ((hp.shrink b).trans_le hk))
    by_cases he : pair G (pick G)
    · obtain ⟨b,hb⟩ := hx.choose he
      have hi := key b (hx.keep h hp he hb)
      cases b <;> omega
    have hf : front G (pick G) ≠ 1 := by
      simp only [Split,good,decide_eq_true_eq] at hp
      simp [pair] at he
      simp [front,pair,he]
      omega
    have hh := (hp.shape.resolve_left fun hu => hf hu.1).2.1
    have hi := key true (strong_block (child_kernel h hp true) (by omega)
      (child_strong h hp (triple_priority h he) true))
    omega

end Poly.Cut
