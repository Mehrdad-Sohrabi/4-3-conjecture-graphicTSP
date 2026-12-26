import Gap.PruneOff
import Gap.PruneUnique

/-! # A pruned tree with physical links and connected off-tree components -/
namespace Gap.Links.Tree
open Finset Expansion Labelled
open scoped Classical
noncomputable section

variable {W K : Type} (B : Tree W) (D : W → Prop) (G : SimpleGraph W)

structure Augmented (U E : Type) [Fintype U] [Fintype E] where
  p : U → W
  a : E → U
  b : E → U
  level : U → ℕ
  injective : Function.Injective p
  contains : ∀ v, B.Kept D v → ∃ u, p u = v
  tree : ∀ v, B.Kept D v → v ≠ B.root → ∃ e, p (a e) = v ∧ p (b e) = B.parent v
  distinct : ∀ e d, a e = a d → b e = b d → e = d
  physical : ∀ e, G.Adj (p (a e)) (p (b e))
  safe : noBridge a b
  ordered : ∀ e, level (b e) < level (a e)
  trunk : ∀ u, B.Kept D (p u) → p u ≠ B.root →
    ∀ e d f, a e = u → a d = u → a f = u → e ≠ d → e ≠ f → d = f
  remote : ∀ u, ¬B.Kept D (p u) → ∃! e, a e = u

lemma piece_inj (site : W → W → K) {A : B.PiecePoint D G site → Prop} :
    Function.Injective (Sum.elim (Subtype.val : B.KeptV D → W)
      (fun z : {z // A z} => z.val.snd.val)) := by
  have dis (v : B.KeptV D) (z : {z // A z}) : v.val ≠ z.val.snd.val := by
    intro h
    exact (B.pieces D G site).apart z.val.fst v (by change v.val ∈ _; rw [h];exact z.val.snd.property)
  rintro (v|z) (w|u) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (dis v u h).elim
  · exact (dis w z h.symm).elim
  apply congrArg Sum.inr
  apply Subtype.ext
  obtain ⟨⟨i,x,hx⟩,_⟩ := z
  obtain ⟨⟨j,y,hy⟩,_⟩ := u
  change x = y at h
  subst y
  have eq := B.disjoint D G site hx hy
  subst j
  rfl

lemma three_edges {E U : Type} (a : E → U) (u : U) {S : Finset E} 
    (hm : ∀ i, a i = u → i ∈ S) (h : S.card ≤ 2) :
    ∀ e d f, a e = u → a d = u → a f = u → e ≠ d → e ≠ f → d = f := by
  intro e d f he hd hf hed hef
  have hs : (S.erase e).card ≤ 1 := by
    rw [card_erase_of_mem (hm _ he)]
    exact Nat.sub_le_sub_right h 1
  exact card_le_one.mp hs _ (mem_erase.mpr ⟨hed.symm,hm _ hd⟩)
    _ (mem_erase.mpr ⟨hef.symm,hm _ hf⟩)

variable [Fintype W]

set_option maxHeartbeats 1200000 in
theorem construct (site : W → W → K) [Nontrivial (B.KeptV D)]
    (hg : TwoConnected G) (hn : 3 ≤ Fintype.card W)
    (ht : ∀ v, B.Kept D v → v ≠ B.root → G.Adj v (B.parent v)) :
    ∃ (U E : Type) (_ : Fintype U) (_ : Fintype E), Nonempty (B.Augmented D G U E) := by
  let P := B.pieces D G site
  let T := B.pruned D
  let R := {q : B.KeptV D × Kind K // P.requested T q.1 q.2}
  let base : R → B.KeptV D := fun q => q.val.1
  let kind : R → Kind K := fun q => q.val.2
  have hc : T.complete base kind := by
    intro v hv
    by_cases hh : T.hasChild v
    · exact ⟨⟨(v,.internal),hv,hh⟩,rfl,(ite_eq_left hh).symm⟩
    exact ⟨⟨(v,.leaf),hv,hh⟩,rfl,(ite_eq_right hh).symm⟩
  have ht' (v : B.KeptV D) (hv : v ≠ T.root) : G.Adj (P.pos v) (P.pos (T.parent v)) :=
    ht v.val v.property (fun h => hv (Subtype.ext h))
  obtain ⟨H,C,exit,pin,root,F,g,hb,he,hd,hu,hz,_⟩ :=
    Pieces.pruned (D:=P) hg hn hc (fun r => r.property) ht' (B.connectedParts D G site)
  let U := B.KeptV D ⊕ F.Vertex pin
  let E := (T.Branch ⊕ C.RealLink (Pieces.real C)) ⊕ F.Label pin
  let p : U → W := Sum.elim P.pos (fun z => z.val.snd.val)
  let a := expand (Choice.coreTail T C (Pieces.real C)) (F.source pin (C.fromVirtual (Pieces.real C)))
  let b := expand (Choice.coreHead T C (Pieces.real C)) (F.target pin exit)
  refine ⟨U,E,inferInstance,inferInstance,⟨⟨p,a,b,g,B.piece_inj D G site,?_,?_,Pieces.unique C F pin exit hz,he,hb,hd,?_,?_⟩⟩⟩
  · exact fun v hv => ⟨.inl ⟨v,hv⟩,rfl⟩
  · intro v hv hn
    exact ⟨.inl (.inl ⟨⟨v,hv⟩,fun he => hn (congrArg Subtype.val he)⟩),rfl,rfl⟩
  · rintro (v|z) hv hn
    · have hv' := (hu v (fun he => hn (congrArg Subtype.val he))).2
      refine three_edges a (.inl v) ?_ hv'
      intro i hi
      simp only [mem_filter,mem_univ,true_and]
      exact hi
    exact (P.apart z.val.fst ⟨_,hv⟩ z.val.snd.property).elim
  · rintro (v|z) hh
    · exact (hh v.property).elim
    exact hz z

end
end Gap.Links.Tree
