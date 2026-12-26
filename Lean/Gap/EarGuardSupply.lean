import Gap.EarGuard

/-! # Availability of the stronger site tests in a block -/
noncomputable section
namespace Gap.Links.Network
open Finset
open scoped Classical
variable {V W E I K R : Type} {B : Tree V} {G : SimpleGraph W}
  (N : Network B G E I K)
  {i : I} {u v a b d : V} {y w : W} {k : Kind K}

def markCross (u : V) (k : Kind K) := ∃ e a b,
  N.links.joins e a b ∧ a ∈ B.shore N.site u k ∧
    B.away N.site (B.mark N.site N.links) u k e b

lemma mark_virtual (hi : N.touch i a) (hj : N.touch i b)
    (ha : a ∈ B.shore N.site u k) (hb : b ∉ B.shore N.site u k)
    (hbu : b ≠ u) (hhu : N.hub i ≠ u) : N.markCross u k := by
  by_cases h : N.hub i ∈ B.shore N.site u k
  · obtain ⟨e,he⟩ := N.virtual_edge hj (fun he => hb (he.symm ▸ h))
    exact ⟨e,_,_,he.symm,h,hb,Tree.allowed_away _ _ hbu⟩
  · obtain ⟨e,he⟩ := N.virtual_edge hi (fun he => h (he ▸ ha))
    exact ⟨e,_,_,he,ha,h,Tree.allowed_away _ _ hhu⟩

lemma mark_direct (ha : a ∈ B.shore N.site u k) (hau : a ≠ u)
    (hb : b ∉ B.shore N.site u k) (hbu : b ≠ u)
    (he : G.Adj (N.pos a) (N.pos b)) : N.markCross u k := by
  have hpa : B.parent a ≠ b := by
    intro h
    subst b
    exact hb (Tree.between ha ((Tree.in_subtree ha).parent hau) hbu (B.parent_step a))
  have hpb : B.parent b ≠ a := by
    intro h
    subst a
    exact hb (Tree.closed ha (B.parent_step b))
  obtain ⟨e,hj,_⟩ := N.direct a b he hpa hpb
  exact ⟨e,a,b,hj,ha,hb,Tree.allowed_away _ _ hbu⟩

variable [Fintype W]

lemma mark_shore (hg : TwoConnected G) (hlo : u ∉ B.shore N.site u k)
    (ha : a ∈ B.shore N.site u k) (hb : b ∉ B.shore N.site u k) (hbu : b ≠ u) :
    N.markCross u k := by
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
  obtain ⟨z,hz,y,hy,hyu,hzy⟩ := hg (N.pos u) S (mt (hmem u).mp hlo)
    ⟨_,(hmem a).mpr ha⟩ ⟨_,mt (hmem b).mp hb,N.inj.ne hbu⟩
  rcases (mem_filter.mp hz).2 with ⟨v,hv,rfl⟩ | ⟨i,hi,v,hv,ht⟩
  · rcases N.part y with ⟨w,rfl⟩ | ⟨i,hi⟩
    · exact N.mark_direct hv (ne_of_mem_of_not_mem hv (show u ∉ D from hlo)) (mt (hmem w).mpr hy)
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
    exact N.mark_virtual ht ⟨z,hi,hzy.symm⟩ hv (mt (hmem w).mpr hy)
      (fun h => hyu (congrArg N.pos h)) hhu


theorem guarded (hg : TwoConnected G) (hn : 3 ≤ Fintype.card W)
    (hv : B.Duties N.site d u k) : N.markCross u k := by
  cases k with
  | leaf =>
    obtain ⟨e,a,b,hj,ha,hb,_⟩ := N.leaf hg hn (u:=u) hv
    exact ⟨e,a,b,hj,ha,hb,trivial⟩
  | internal =>
    obtain ⟨hu,a,ha,hp⟩ := hv
    exact N.mark_shore hg (by simp [Tree.shore]) (a:=a) (b:=B.root)
      ⟨hp ▸ B.parent_step a,ha⟩ (fun h => hu (Tree.in_subtree h).at_root) hu.symm
  | site c =>
    obtain ⟨⟨⟨a,ha⟩,b,hb,hb'⟩,_⟩ := hv
    exact N.mark_shore hg (fun h => Tree.below_site h rfl) ha.mem hb' hb

end Gap.Links.Network
