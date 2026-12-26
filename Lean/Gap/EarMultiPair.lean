import Gap.EarLayerGrowth

/-! # Internal bypasses on the embedded pruned network -/
noncomputable section
namespace Gap.Links.Tree
open Finset Expansion Labelled
open scoped Classical
variable {V U E W K : Type}

lemma no_top {B : Tree V} {L : Ends V E} {site : V → K} {atEnd : E → V → K}
    (C : Choice (B.tests site atEnd (Subtype.val : B.Branch → V) (fun r =>
      if B.hasChild r.val then Kind.internal else Kind.leaf)) L)
    (v : V) (hp : B.parent v = B.root) (hc : B.hasChild v) (e : ↥C.chosen) :
    C.tail e ≠ v := by
  intro h
  have hin := C.inside e
  change C.tail e ∈ B.shore site (C.test e).val
    (if B.hasChild (C.test e).val then .internal else .leaf) at hin
  rw [h] at hin
  by_cases hn : v = (C.test e).val
  · rw [← hn,ite_eq_left hc] at hin
    exact hin.2 rfl
  have hy := (Tree.in_subtree hin).parent hn
  rw [hp] at hy
  exact (C.test e).property hy.at_root

variable (B : Tree W) (D : W → Prop) (G : SimpleGraph W)
variable [Fintype W]

set_option maxHeartbeats 1200000 in
theorem construct_pair (site : W → W → K) [Nontrivial (B.KeptV D)]
    (u : B.KeptV D) (hp : B.parent u.val = B.root) (hh : (B.pruned D).hasChild u)
    (hg : TwoConnected G) (hn : 3 ≤ Fintype.card W)
    (ht : ∀ v, B.Kept D v → v ≠ B.root → G.Adj v (B.parent v)) :
    ∃ (U E : Type) (_ : Fintype U) (_ : Fintype E), ∃ A : B.Augmented D G U E,
      (B.pruned D).Bypass Subtype.val (A.p ∘ A.a) (A.p ∘ A.b) ∧
      (∀ e, A.p (A.a e) = u.val → A.p (A.b e) = B.root) := by
  let P := B.pieces D G site
  let T := B.pruned D
  let base : T.Branch → B.KeptV D := Subtype.val
  let kind : T.Branch → Kind K := fun r => if T.hasChild r.val then .internal else .leaf
  have hc : T.complete base kind := fun v hv => ⟨⟨v,hv⟩,rfl,rfl⟩
  have hr (r : T.Branch) : P.requested T (base r) (kind r) := by
    unfold kind
    split <;> exact ⟨r.property,by assumption⟩
  have ht' (v : B.KeptV D) (hv : v ≠ T.root) : G.Adj (P.pos v) (P.pos (T.parent v)) :=
    ht v.val v.property (fun h => hv (Subtype.ext h))
  obtain ⟨H,C,exit,pin,root,F,g,hby,hb,he,hd,hu,hz,_⟩ :=
    Pieces.pruned_bypass (D:=P) hg hn hc hr ht' (B.connectedParts D G site)
  let U := B.KeptV D ⊕ F.Vertex pin
  let E := (T.Branch ⊕ C.RealLink (Pieces.real C)) ⊕ F.Label pin
  let p : U → W := Sum.elim P.pos (fun z => z.val.snd.val)
  let a := expand (Choice.coreTail T C (Pieces.real C)) (F.source pin (C.fromVirtual (Pieces.real C)))
  let b := expand (Choice.coreHead T C (Pieces.real C)) (F.target pin exit)
  refine ⟨U,E,inferInstance,inferInstance,⟨p,a,b,g,B.piece_inj D G site,?_,?_,Pieces.unique C F pin exit hz,he,hb,hd,?_,?_⟩,
    hby.map p (B.piece_inj D G site),?_⟩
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
  have hn := no_top C u (Subtype.ext hp) hh
  rintro ((v|e)|(z|e)) hm
  · change B.parent v.val.val = B.root
    exact (congrArg B.parent hm).trans hp
  · exact (hn e.val (Subtype.ext hm)).elim
  · have hi : z.val.snd.val = u.val := hm
    exact (P.apart z.val.fst u (show u.val ∈ P.off z.val.fst from hi ▸ z.val.snd.property)).elim
  exact (hn e.val (Subtype.ext hm)).elim

end Gap.Links.Tree
