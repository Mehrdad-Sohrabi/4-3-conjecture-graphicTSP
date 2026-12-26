import Gap.EarPrunedExpanded

/-! # Internal bypasses on the embedded pruned network -/
noncomputable section
namespace Gap.Links.Tree
open Finset Expansion Labelled
open scoped Classical
variable {V U E W K : Type}

lemma Bypass.map {B : Tree V} {p : V → U} {a b : E → U} (h : B.Bypass p a b)
    (f : U → W) (hf : Function.Injective f) :
    B.Bypass (f ∘ p) (f ∘ a) (f ∘ b) := by
  intro k hk hc
  obtain ⟨w,hw,hp,he⟩ := h k hk hc
  refine ⟨w,hw,hp,?_⟩
  exact fun c h => he (c ∘ f) (fun e ha hb => h e (hf.ne ha) (hf.ne hb))

variable (B : Tree W) (D : W → Prop) (G : SimpleGraph W)
variable [Fintype W]

set_option maxHeartbeats 1200000 in
theorem construct_bypass (site : W → W → K) [Nontrivial (B.KeptV D)]
    (hg : TwoConnected G) (hn : 3 ≤ Fintype.card W)
    (ht : ∀ v, B.Kept D v → v ≠ B.root → G.Adj v (B.parent v)) :
    ∃ (U E : Type) (_ : Fintype U) (_ : Fintype E), ∃ A : B.Augmented D G U E,
      (B.pruned D).Bypass Subtype.val (A.p ∘ A.a) (A.p ∘ A.b) := by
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
  obtain ⟨H,C,exit,pin,root,F,g,hby,hb,he,hd,hu,hz,_⟩ :=
    Pieces.pruned_bypass (D:=P) hg hn hc (fun r => r.property) ht' (B.connectedParts D G site)
  let U := B.KeptV D ⊕ F.Vertex pin
  let E := (T.Branch ⊕ C.RealLink (Pieces.real C)) ⊕ F.Label pin
  let p : U → W := Sum.elim P.pos (fun z => z.val.snd.val)
  let a := expand (Choice.coreTail T C (Pieces.real C)) (F.source pin (C.fromVirtual (Pieces.real C)))
  let b := expand (Choice.coreHead T C (Pieces.real C)) (F.target pin exit)
  refine ⟨U,E,inferInstance,inferInstance,⟨p,a,b,g,B.piece_inj D G site,?_,?_,Pieces.unique C F pin exit hz,he,hb,hd,?_,?_⟩,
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
