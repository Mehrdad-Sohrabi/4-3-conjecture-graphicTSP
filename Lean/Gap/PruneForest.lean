import Gap.PruneTree

/-! # All prescribed forest edges survive pruning -/
namespace Gap.Cover
open Finset Slots Contraction Links
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)
    (P : Plan C.packing G)

def mandatory (k : C.Piece) :=
  Contraction.Plain k ∨ ∃ j, (prescribed C.packing).Adj k j

abbrev trunk := P.tree.pruned C.mandatory
abbrev TrunkV := P.tree.KeptV C.mandatory

lemma mandatory_ring (k : C.Piece) (h : C.mandatory k) (hp : ¬Contraction.Plain k) :
    C.RingMember k := by
  obtain ⟨_,hn,i,j,rfl,rfl,he⟩ := h.resolve_left hp
  exact ⟨i,rfl,(C.bridge_corner he hn hp).1⟩

lemma on_trunk {k j : C.Piece} (h : (prescribed C.packing).Adj k j) :
    P.tree.Kept C.mandatory k := P.tree.keep _ k (.inr ⟨j,h⟩)

lemma trunk_adj (k : C.TrunkV P) (hn : k ≠ (C.trunk P).root) :
    (graph C.packing G).Adj k.val ((C.trunk P).parent k).val := by
  have h : k.val ≠ P.tree.root := fun hh => hn (Subtype.ext hh)
  exact ⟨fun he => (P.tree.down _ h).ne (congrArg P.tree.depth he.symm),_,_,P.lo k.val,P.hi k.val,P.adj k.val h⟩

lemma trunk_keeps {i j : V} (h : C.packing.Adj i j) (hne : C.owner i ≠ C.owner j) :
    ∃ u v : C.TrunkV P, u.val = C.owner i ∧ v.val = C.owner j ∧
      (((C.trunk P).parent u = v ∧ P.lower u.val = i ∧ P.upper u.val = j) ∨
       ((C.trunk P).parent v = u ∧ P.lower v.val = j ∧ P.upper v.val = i)) := by
  have h₀ := collapse _ h hne
  refine ⟨⟨_,C.on_trunk P h₀⟩,⟨_,C.on_trunk P h₀.symm⟩,rfl,rfl,?_⟩
  rcases P.retained h hne with h₁|h₂
  · exact .inl ⟨Subtype.ext (P.parent_of_pair h₁.2),h₁⟩
  exact .inr ⟨Subtype.ext (P.parent_of_pair h₂.2),h₂⟩

lemma trunk_leaf (k : C.TrunkV P) (hn : k ≠ (C.trunk P).root)
    (hl : ¬(C.trunk P).hasChild k) :
    (Contraction.Plain k.val ∧ 1 ≤ C.allowance k.val) ∨
      (C.RingMember k.val ∧ C.packing.Adj (P.lower k.val) (P.upper k.val)) := by
  have ha := P.tree.kept_leaf C.mandatory k hn hl
  have he (j) (h : (prescribed C.packing).Adj k.val j) :
      P.tree.parent k.val = j ∧ C.packing.Adj (P.lower k.val) (P.upper k.val) := by
    obtain ⟨hn',i,y,hi,rfl,hy⟩ := h
    obtain ⟨u,v,hu,hv,hp⟩ := C.trunk_keeps P hy (fun h => hn' (hi.symm.trans h))
    have hk : u = k := Subtype.ext (hu.trans hi)
    subst u
    rcases hp with ⟨h₁,h₂,h₃⟩|⟨h₁,_⟩
    · exact ⟨(congrArg Subtype.val h₁).trans hv,by rw [h₂,h₃];exact hy⟩
    exact (hl ⟨v,fun h => hn' ((congrArg Subtype.val h.symm).trans hv),h₁⟩).elim
  by_cases hp : Contraction.Plain k.val
  · have hh : (neigh (prescribed C.packing) k.val).card ≤ 1 :=
      card_le_one.mpr (fun i hi j hj => (he i (mem_neigh.mp hi)).1.symm.trans (he j (mem_neigh.mp hj)).1)
    have := C.plain_allowance hp
    exact .inl ⟨hp,by omega⟩
  obtain ⟨j,hj⟩ := ha.resolve_left hp
  exact .inr ⟨C.mandatory_ring _ ha hp,(he j hj).2⟩

end
end Gap.Cover
