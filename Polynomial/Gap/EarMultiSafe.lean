import Gap.EarMultiExpanded

/-! # Internal bypasses on the embedded pruned network -/
noncomputable section
namespace Gap.Links.Tree
open Finset Expansion Labelled
open scoped Classical
variable {V U E W K : Type}

lemma BypassFor.map {P : V → Prop} {B : Tree V} {p : V → U} {a b : E → U} (h : B.BypassFor P p a b)
    (f : U → W) (hf : Function.Injective f) :
    B.BypassFor P (f ∘ p) (f ∘ a) (f ∘ b) := by
  intro k hk hc hP
  obtain ⟨w,hw,hp,he⟩ := h k hk hc hP
  refine ⟨w,hw,hp,?_⟩
  exact fun c h => he (c ∘ f) (fun e ha hb => h e (hf.ne ha) (hf.ne hb))

variable (B : Tree W) (D : W → Prop) (G : SimpleGraph W)
structure Arcs (par : W → W → Prop) (U E : Type) [Fintype U] [Fintype E] where
  p : U → W
  a : E → U
  b : E → U
  level : U → ℕ
  injective : Function.Injective p
  contains : ∀ v, B.Kept D v → ∃ u, p u = v
  tree : ∀ v, B.Kept D v → v ≠ B.root → ∃ e, p (a e) = v ∧ p (b e) = B.parent v
  distinct : ∀ e d, a e = a d → b e = b d → e = d ∨ par (p (a e)) (p (b e))
  physical : ∀ e, G.Adj (p (a e)) (p (b e))
  safe : noBridge a b
  ordered : ∀ e, level (b e) < level (a e)
  trunk : ∀ u, B.Kept D (p u) → p u ≠ B.root →
    ∀ e d f, a e = u → a d = u → a f = u → e ≠ d → e ≠ f → d = f
  remote : ∀ u, ¬B.Kept D (p u) → ∃! e, a e = u

variable [Fintype W]

set_option maxHeartbeats 1200000 in
theorem construct_arcs (site : W → W → K) {par : W → W → Prop}
    (hg : G.Connected) (hs : Redundant G par)
    (ht : ∀ v, B.Kept D v → v ≠ B.root → G.Adj v (B.parent v)) :
    ∃ (U E : Type) (_ : Fintype U) (_ : Fintype E), ∃ A : B.Arcs D G par U E,
      (B.pruned D).BypassFor (fun v => Contraction.Noncut G v.val) Subtype.val (A.p ∘ A.a) (A.p ∘ A.b) := by
  let P := B.pieces D G site
  let T := B.pruned D
  let base : T.Branch → B.KeptV D := Subtype.val
  let kind : T.Branch → Kind K := fun q =>
    if T.hasChild q.val ∧ Contraction.Noncut G (P.pos q.val) then .internal else .leaf
  have hc : T.Required (fun v => Contraction.Noncut G (P.pos v)) base kind :=
    fun v hv => ⟨⟨v,hv⟩,rfl,rfl⟩
  have ht' (v : B.KeptV D) (hv : v ≠ T.root) : G.Adj (P.pos v) (P.pos (T.parent v)) :=
    ht v.val v.property (fun h => hv (Subtype.ext h))
  obtain ⟨H,C,exit,pin,root,F,g,hby,hb,he,hd,hu,hz,_⟩ :=
    Pieces.Bundle.pruned (D:=P) hg hs hc (fun r => ⟨r.property,rfl⟩) ht' (B.connectedParts D G site)
  let U := B.KeptV D ⊕ F.Vertex pin
  let E := (T.Branch ⊕ C.RealLink (Pieces.Bundle.real C)) ⊕ F.Label pin
  let p : U → W := Sum.elim P.pos (fun z => z.val.snd.val)
  let a := expand (Choice.coreTail T C (Pieces.Bundle.real C)) (F.source pin (C.fromVirtual (Pieces.Bundle.real C)))
  let b := expand (Choice.coreHead T C (Pieces.Bundle.real C)) (F.target pin exit)
  refine ⟨U,E,inferInstance,inferInstance,⟨p,a,b,g,B.piece_inj D G site,?_,?_,Pieces.Bundle.unique C F pin exit hz,he,hb,hd,?_,?_⟩,
    hby.map p (B.piece_inj D G site)⟩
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

end Gap.Links.Tree
