import Poly.CutWidth

/-! # Every minimum cut of cardinality two or three is enumerated -/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
open Finset
variable {G : MGraph} {A T : Finset ℕ} {S : Ids} {k : ℕ}

theorem after_spec (B : Ids) (e : G.Edge) :
    G.edgeSet (after G B) e ↔ e.val ∉ B := by
  unfold MGraph.edgeSet after ids
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem triple (hk : k = 2 ∨ k = 3) (he : (delta G A).card = k) :
    ∃ B ∈ tests G, ∀ e : G.Edge, G.edgeSet (after G B) e ↔ e ∉ delta G A := by
  have ht (e f g : G.Edge) : [e.val,f.val,g.val] ∈ tests G := by
    exact List.mem_flatMap.mpr ⟨e.val,List.mem_range.mpr e.isLt,List.mem_flatMap.mpr
      ⟨f.val,List.mem_range.mpr f.isLt,List.mem_map.mpr ⟨g.val,List.mem_range.mpr g.isLt,rfl⟩⟩⟩
  rcases hk with rfl|rfl
  · obtain ⟨e,f,_,hh⟩ := card_eq_two.mp he
    refine ⟨_,ht e f f,?_⟩
    intro i
    rw [after_spec,hh]
    simp [Fin.val_inj]
  obtain ⟨e,f,g,_,_,_,hh⟩ := card_eq_three.mp he
  refine ⟨_,ht e f g,?_⟩
  intro i
  rw [after_spec,hh]
  simp [Fin.val_inj]

theorem delta_equal (hs : Strong G k) (hk : 0 < k)
    (ha : Proper G A) (hle : T ⊆ A)
    (he : delta G T = delta G A) : T = A := by
  apply Subset.antisymm hle
  intro i hi
  by_contra hn
  have hp : Proper G (A \ T) := by
    obtain ⟨j,hj,hj'⟩ := ha.2.2
    exact ⟨sdiff_subset.trans ha.1,⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩,j,hj,
      fun h => hj' (mem_sdiff.mp h).1⟩
  have hn : delta G (A \ T) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e
    have hh : e ∈ delta G T ↔ e ∈ delta G A := by rw [he]
    have h₁ : (G.ends e).1 ∈ T → (G.ends e).1 ∈ A := fun h => hle h
    have h₂ : (G.ends e).2 ∈ T → (G.ends e).2 ∈ A := fun h => hle h
    simp only [boundary,mem_sdiff] at *
    tauto
  have := hs _ hp
  rw [hn,card_empty] at this
  omega

theorem recover (hw : G.WF) (hs : Strong G k) (hk : k = 2 ∨ k = 3)
    (ha : Proper G A) (he : (delta G A).card = k) :
    ∃ S ∈ shores G, S.toFinset = A := by
  obtain ⟨B,hB,hb⟩ := triple hk he
  obtain ⟨x,hx⟩ := ha.2.1
  have hx' := List.mem_toFinset.mp (ha.1 hx)
  let S := G.reachSel (after G B) [x]
  refine ⟨S,List.mem_flatMap.mpr ⟨B,hB,List.mem_map.mpr ⟨x,hx',rfl⟩⟩,?_⟩
  have hmem (v) : v ∈ S.toFinset ↔ G.Linked (G.edgeSet (after G B)) x v := by
    simp only [S,List.mem_toFinset,MGraph.mem_reachSel hw,List.mem_singleton,exists_eq_left,hx',true_and]
  have hle : S.toFinset ⊆ A := by
    intro i hi
    have hh (e) (hp : G.edgeSet (after G B) e) :
        (G.ends e).1 ∈ A ↔ (G.ends e).2 ∈ A := not_not.mp
      (mt (boundary _).mpr ((hb e).mp hp))
    exact (MGraph.Linked.iff_of_forall (P:=fun i => i ∈ A) hh ((hmem i).mp hi)).mp hx
  have ht : Proper G S.toFinset := by
    obtain ⟨y,hy,hy'⟩ := ha.2.2
    exact ⟨hle.trans ha.1,⟨x,(hmem _).mpr (MGraph.Linked.refl _ _)⟩,y,hy,fun h => hy' (hle h)⟩
  have hd : delta G S.toFinset ⊆ delta G A := by
    intro e h
    by_contra hn
    have h₁ := MGraph.linked_ends (G:=G) ((hb e).mpr hn)
    apply (boundary _).mp h
    rw [hmem,hmem]
    exact ⟨fun h => h.trans h₁,fun h => h.trans h₁.symm⟩
  exact delta_equal hs (by omega) ha hle
    (eq_of_subset_of_card_le hd (he.le.trans (hs _ ht)))

end Poly.Cut
