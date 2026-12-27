import Gap.EarGuardExpanded

/-! # Internal bypasses on the embedded pruned network -/
noncomputable section
namespace Gap.Links.Pieces
open Finset Labelled Expansion
open scoped Classical
noncomputable section

variable {V W I K R : Type} {G : SimpleGraph W} {B : Tree V}
  {D : Pieces G V I K} {H : D.Centers B}
  {base : R → V} {kind : R → Kind K}
  (C : Choice (B.tests H.network.site (B.mark H.network.site H.ends) base kind) H.ends)
  {root : I → D.Interior} (P : Forest (fun z : D.Interior => z.fst) root D.adjacent)
  (pin : C.Virtual (real C) → D.Interior) (exit : I → V)

lemma mark_nontree (d : C.RealLink (real C)) :
    B.parent (C.tail d.val) ≠ C.head d.val := by
  obtain ⟨p,hp⟩ := d.property
  have hj := C.joins d.val
  rw [hp] at hj
  change (p.val.1 = C.tail d.val ∧ p.val.2 = C.head d.val) ∨
    (p.val.1 = C.head d.val ∧ p.val.2 = C.tail d.val) at hj
  have := p.property.2
  grind

lemma mark_unique [Fintype V] [Fintype W] [Fintype I] :
    let a := expand (Choice.coreTail B C (real C)) (P.source pin (C.fromVirtual (real C)))
    let b := expand (Choice.coreHead B C (real C)) (P.target pin exit)
    (∀ z : P.Vertex pin, ∃! e, a e = .inr z) →
    ∀ e d, a e = a d → b e = b d → e = d := by
  intro a b hz e d ha hb
  have hn := C.unique_tail (B.prefixProperty H.network.site (B.mark H.network.site H.ends) base kind)
  have hh (z : P.Vertex pin) (he : a e = .inr z) : e = d :=
    (hz z).unique he (ha.symm.trans he)
  cases e with
  | inl e =>
    cases e with
    | inl v =>
      cases d with
      | inl d =>
        cases d with
        | inl w => exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext (Sum.inl.inj ha)))
        | inr w =>
          have h₁ : v.val = C.tail w.val := Sum.inl.inj ha
          have h₂ : B.parent v.val = C.head w.val := Sum.inl.inj hb
          exact (mark_nontree C w ((congrArg B.parent h₁.symm).trans h₂)).elim
      | inr d => cases d <;> contradiction
    | inr v =>
      cases d with
      | inl d =>
        cases d with
        | inl w =>
          have h₁ : C.tail v.val = w.val := Sum.inl.inj ha
          have h₂ : C.head v.val = B.parent w.val := Sum.inl.inj hb
          exact (mark_nontree C v ((congrArg B.parent h₁).trans h₂.symm)).elim
        | inr w => exact congrArg Sum.inl (congrArg Sum.inr (Subtype.ext (hn (Sum.inl.inj ha))))
      | inr d =>
        cases d with
        | inl z => contradiction
        | inr w => exact (w.property ((hn (Sum.inl.inj ha)) ▸ v.property)).elim
  | inr e =>
    cases e with
    | inl z => exact hh z rfl
    | inr v =>
      cases d with
      | inl d =>
        cases d with
        | inl w => contradiction
        | inr w => exact (v.property ((hn (Sum.inl.inj ha)).symm ▸ w.property)).elim
      | inr d =>
        cases d with
        | inl z => contradiction
        | inr w => exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext (hn (Sum.inl.inj ha))))

end
end Gap.Links.Pieces

namespace Gap.Links.Tree
open Finset Expansion Labelled
open scoped Classical
variable {V U E W K : Type}

lemma no_dummy {B : Tree V} {L : Ends V E} {site : V → K} {atEnd : E → V → K}
    {R : Type} {base : R → V} {kind : R → Kind K}
    (C : Choice (B.tests site atEnd base kind) L)
    (v : V) (hp : B.parent v = B.root) (hc : B.hasChild v)
    (hd : ∀ r, B.Duties site v (base r) (kind r))
    (e : ↥C.chosen) : C.tail e ≠ v := by
  intro h
  have hin := C.inside e
  change C.tail e ∈ B.shore site (base (C.test e)) (kind (C.test e)) at hin
  rw [h] at hin
  have h₀ := hd (C.test e)
  cases he : kind (C.test e) with
  | leaf =>
    rw [he] at hin h₀
    have hn : v ≠ base (C.test e) := fun hh => h₀.2 (hh ▸ hc)
    have hy := (Tree.in_subtree hin).parent hn
    rw [hp] at hy
    exact h₀.1 hy.at_root
  | internal =>
    rw [he] at hin h₀
    have hy := (Tree.in_subtree hin).parent hin.2
    rw [hp] at hy
    exact h₀.1 hy.at_root
  | site c =>
    rw [he] at hin h₀
    exact h₀.2 hin

variable (B : Tree W) (D : W → Prop) (G : SimpleGraph W)
variable [Fintype W]

set_option maxHeartbeats 1200000 in
theorem construct_guard (site : W → W → K) [Nontrivial (B.KeptV D)]
    (u : B.KeptV D) (hp : B.parent u.val = B.root) (hh : (B.pruned D).hasChild u)
    (hg : TwoConnected G) (hn : 3 ≤ Fintype.card W)
    (ht : ∀ v, B.Kept D v → v ≠ B.root → G.Adj v (B.parent v)) :
    ∃ (U E : Type) (_ : Fintype U) (_ : Fintype E), ∃ A : B.Augmented D G U E,
      (B.pruned D).Bypass Subtype.val (A.p ∘ A.a) (A.p ∘ A.b) ∧
      (B.pruned D).Guard (fun v => site (B.parent v.val) v.val) u Subtype.val (A.p ∘ A.a) (A.p ∘ A.b) ∧
      (∀ e, A.p (A.a e) = u.val → A.p (A.b e) = B.root) := by
  let P := B.pieces D G site
  let T := B.pruned D
  let s (v : B.KeptV D) := site (B.parent v.val) v.val
  let R := {q : B.KeptV D × Kind K // T.Duties s u q.1 q.2}
  let base (q : R) : B.KeptV D := q.val.1
  let kind (q : R) : Kind K := q.val.2
  have hc : T.complete base kind := by
    intro v hv
    by_cases h : T.hasChild v
    · exact ⟨⟨(v,.internal),hv,h⟩,rfl,(ite_eq_left h).symm⟩
    exact ⟨⟨(v,.leaf),hv,h⟩,rfl,(ite_eq_right h).symm⟩
  have hr (r : R) : T.Duties s u (base r) (kind r) := r.property
  have hs (v c) (h : T.Duties s u v (.site c)) : ∃ r, base r = v ∧ kind r = .site c :=
    ⟨⟨(v,.site c),h⟩,rfl,rfl⟩
  have ht' (v : B.KeptV D) (hv : v ≠ T.root) : G.Adj (P.pos v) (P.pos (T.parent v)) :=
    ht v.val v.property (fun h => hv (Subtype.ext h))
  obtain ⟨H,C,exit,pin,root,F,g,hby,hguard,hb,he,hd,hu,hz⟩ :=
    Pieces.pruned_guard (D:=P) hg hn hc u hr hs ht' (B.connectedParts D G site)
  let U := B.KeptV D ⊕ F.Vertex pin
  let E := (T.Branch ⊕ C.RealLink (Pieces.real C)) ⊕ F.Label pin
  let p : U → W := Sum.elim P.pos (fun z => z.val.snd.val)
  let a := expand (Choice.coreTail T C (Pieces.real C)) (F.source pin (C.fromVirtual (Pieces.real C)))
  let b := expand (Choice.coreHead T C (Pieces.real C)) (F.target pin exit)
  refine ⟨U,E,inferInstance,inferInstance,⟨p,a,b,g,B.piece_inj D G site,?_,?_,Pieces.mark_unique C F pin exit hz,he,hb,hd,?_,?_⟩,
    hby.map p (B.piece_inj D G site),hguard.map p (B.piece_inj D G site),?_⟩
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
  have hn := no_dummy C u (Subtype.ext hp) hh hr
  rintro ((v|e)|(z|e)) hm
  · change B.parent v.val.val = B.root
    exact (congrArg B.parent hm).trans hp
  · exact (hn e.val (Subtype.ext hm)).elim
  · have hi : z.val.snd.val = u.val := hm
    exact (P.apart z.val.fst u (show u.val ∈ P.off z.val.fst from hi ▸ z.val.snd.property)).elim
  exact (hn e.val (Subtype.ext hm)).elim

end Gap.Links.Tree
