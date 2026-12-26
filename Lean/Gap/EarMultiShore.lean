import Gap.EarMultiCenters

/-! # Requests on an arbitrary connected quotient

If deleting the base keeps the graph connected, request a crossing
entirely avoiding the base. Otherwise cross the full lower subtree.
A bridge in the simple quotient can use a second physical label.
-/
noncomputable section
namespace Gap.Links
open Finset Contraction
open scoped Classical
variable {V W E I K R : Type} {B : Tree V} {G : SimpleGraph W}

def Redundant (G : SimpleGraph W) (par : W → W → Prop) :=
  ∀ (S : Finset W) (i j : W), i ∈ S → j ∉ S → G.Adj i j → ¬par i j →
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧ (a ≠ i ∨ b ≠ j)

namespace Network
variable [Fintype W] (N : Network B G E I K) {u a b : V} {k : Kind K}

lemma noncut_shore (hg : Noncut G (N.pos u)) (hlo : u ∉ B.shore N.site u k)
    (ha : a ∈ B.shore N.site u k) (hb : b ∉ B.shore N.site u k) (hbu : b ≠ u) :
    N.crosses u k := by
  let D := B.shore N.site u k
  let S := univ.filter fun w =>
    (∃ v ∈ D, N.pos v = w) ∨ (∃ i, w ∈ N.off i ∧ ∃ v ∈ D, N.touch i v)
  have hmem (v) : N.pos v ∈ S ↔ v ∈ D := by
    constructor
    · intro h
      rcases (mem_filter.mp h).2 with ⟨w,hw,he⟩ | ⟨i,hi,_⟩
      · exact N.inj he ▸ hw
      · exact (N.apart i v hi).elim
    · exact fun h => mem_filter.mpr ⟨mem_univ _,.inl ⟨v,h,rfl⟩⟩
  obtain ⟨z,hz,y,hy,hyu,hzy⟩ := hg S (mt (hmem u).mp hlo)
    ⟨_,(hmem a).mpr ha⟩ ⟨_,mt (hmem b).mp hb,N.inj.ne hbu⟩
  rcases (mem_filter.mp hz).2 with ⟨v,hv,rfl⟩ | ⟨i,hi,v,hv,ht⟩
  · rcases N.part y with ⟨w,rfl⟩ | ⟨i,hi⟩
    · exact N.direct_crosses hv (ne_of_mem_of_not_mem hv (show u ∉ D from hlo)) (mt (hmem w).mpr hy)
        (fun h => hyu (congrArg N.pos h)) hzy
    · exact (hy (mem_filter.mpr ⟨mem_univ _, .inr ⟨i,hi,v,hv,y,hi,hzy⟩⟩)).elim
  · have hy' : y ∉ N.off i := fun h => hy (mem_filter.mpr
      ⟨mem_univ _,.inr ⟨i,h,v,hv,ht⟩⟩)
    obtain ⟨w,rfl⟩ := (N.closed i z hi y hzy).resolve_left hy'
    have hhu : N.hub i ≠ u := by
      obtain ⟨p,hp,hvp⟩ := ht
      have hlt := (Tree.in_subtree hv).strict (ne_of_mem_of_not_mem hv (show u ∉ D from hlo))
      intro hh
      have hdup := N.deepest i v p hp hvp
      rw [hh] at hdup
      exact hlt.not_ge hdup
    exact N.virtual_crosses ht ⟨z,hi,hzy.symm⟩ hv (mt (hmem w).mpr hy)
      (fun h => hyu (congrArg N.pos h)) hhu


lemma whole_shore {par : W → W → Prop} (hg : Redundant G par)
    (hu : u ≠ B.root) (ht : G.Adj (N.pos u) (N.pos (B.parent u)))
    (hp : ¬ par (N.pos u) (N.pos (B.parent u))) :
    N.crosses u .leaf := by
  let D := B.shore N.site u .leaf
  let S := univ.filter fun w =>
    (∃ v ∈ D, N.pos v = w) ∨ (∃ i, w ∈ N.off i ∧ ∃ v ∈ D, N.touch i v)
  have hmem (v) : N.pos v ∈ S ↔ v ∈ D := by
    constructor
    · intro h
      rcases (mem_filter.mp h).2 with ⟨w,hw,he⟩ | ⟨i,hi,_⟩
      · exact N.inj he ▸ hw
      · exact (N.apart i v hi).elim
    · exact fun h => mem_filter.mpr ⟨mem_univ _,.inl ⟨v,h,rfl⟩⟩

  have hnp : B.parent u ∉ D := fun h => (B.down u hu).not_ge (Tree.in_subtree h).depth
  obtain ⟨z,hz,y,hy,hzy,hne⟩ := hg S (N.pos u) (N.pos (B.parent u))
    ((hmem _).mpr (B.refl _)) (mt (hmem _).mp hnp) ht hp
  rcases (mem_filter.mp hz).2 with ⟨v,hv,rfl⟩ | ⟨i,hi,v,hv,ht⟩
  · rcases N.part y with ⟨w,rfl⟩ | ⟨i,hi⟩
    · have hw := mt (hmem w).mpr hy
      have hpa : B.parent v ≠ w := by
        rintro rfl
        by_cases hv' : v = u
        · subst v
          simp at hne
        exact hw ((Tree.in_subtree hv).parent hv')
      have hpb : B.parent w ≠ v := by
        rintro rfl
        exact hw (Tree.closed hv (B.parent_step _))
      obtain ⟨e,he,_⟩ := N.direct _ _ hzy hpa hpb
      exact ⟨e,_,_,he,hv,hw,trivial⟩
    · exact (hy (mem_filter.mpr ⟨mem_univ _, .inr ⟨i,hi,v,hv,y,hi,hzy⟩⟩)).elim
  · have hy' : y ∉ N.off i := fun h => hy (mem_filter.mpr
      ⟨mem_univ _,.inr ⟨i,h,v,hv,ht⟩⟩)
    obtain ⟨w,rfl⟩ := (N.closed i z hi y hzy).resolve_left hy'
    have hw := mt (hmem w).mpr hy
    by_cases h : N.hub i ∈ D
    · obtain ⟨e,he⟩ := N.virtual_edge (i:=i) (a:=w) ⟨z,hi,hzy.symm⟩ (fun he => hw (he.symm ▸ h))
      exact ⟨e,_,_,he.symm,h,hw,trivial⟩
    obtain ⟨e,he⟩ := N.virtual_edge ht (fun he => h (he ▸ hv))
    exact ⟨e,_,_,he,hv,h,trivial⟩

end Network

namespace Pieces
variable [Fintype W] {par : W → W → Prop} {D : Pieces G V I K} (H : D.Bundle B par)

lemma Bundle.cover (hg : Redundant G par) (u : V) (hu : u ≠ B.root)
    (ht : G.Adj (D.pos u) (D.pos (B.parent u))) :
    H.network.crosses u (if B.hasChild u ∧ Noncut G (D.pos u) then .internal else .leaf) := by
  split
  · rename_i h
    obtain ⟨⟨a,ha,hp⟩,hn⟩ := h
    exact H.network.noncut_shore hn (by simp [Tree.shore]) (a := a) (b := B.root)
      ⟨hp ▸ B.parent_step a,ha⟩ (fun h => hu (Tree.in_subtree h).at_root) hu.symm
  by_cases hp : par (D.pos u) (D.pos (B.parent u))
  · obtain ⟨e,he⟩ := H.parallel u hu ht hp
    exact ⟨e,_,_,he,B.refl _,fun h => (B.down u hu).not_ge (Tree.in_subtree h).depth,trivial⟩
  exact H.network.whole_shore hg hu ht hp

end Pieces
end Gap.Links
