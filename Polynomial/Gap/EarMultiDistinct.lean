import Gap.EarMultiLinks

/-! # Any parallel pair arises from two available hosts -/
namespace Gap.Links.Pieces.Bundle
open Finset Labelled Expansion
open scoped Classical
noncomputable section

variable {V W I K R : Type} {G : SimpleGraph W} {B : Tree V}
  {D : Pieces G V I K} {par : W → W → Prop} {H : D.Bundle B par}
  {base : R → V} {kind : R → Kind K}
  (C : Choice (B.tests H.network.site H.atEnd base kind) H.ends)
  {root : I → D.Interior} (P : Forest (fun z : D.Interior => z.fst) root D.adjacent)
  (pin : C.Virtual (real C) → D.Interior) (exit : I → V)

lemma unique [Fintype V] [Fintype W] [Fintype I] :
    let p := Sum.elim D.pos (fun z : P.Vertex pin => z.val.snd.val)
    let a := expand (Choice.coreTail B C (real C)) (P.source pin (C.fromVirtual (real C)))
    let b := expand (Choice.coreHead B C (real C)) (P.target pin exit)
    (∀ z : P.Vertex pin, ∃! e, a e = .inr z) →
    ∀ e d, a e = a d → b e = b d → e = d ∨ par (p (a e)) (p (b e)) := by
  intro p a b hz e d ha hb
  have hn := C.unique_tail (B.prefixProperty H.network.site H.atEnd base kind)
  have hh (z : P.Vertex pin) (he : a e = .inr z) : e = d :=
    (hz z).unique he (ha.symm.trans he)
  cases e with
  | inl e =>
    cases e with
    | inl v =>
      cases d with
      | inl d =>
        cases d with
        | inl w => exact .inl (congrArg Sum.inl (congrArg Sum.inl (Subtype.ext (Sum.inl.inj ha))))
        | inr w =>
          have h₁ : v.val = C.tail w.val := Sum.inl.inj ha
          have h₂ : B.parent v.val = C.head w.val := Sum.inl.inj hb
          right
          change par (D.pos v.val) (D.pos (B.parent v.val))
          rw [h₂,h₁]
          exact parallel_pair C w ((congrArg B.parent h₁.symm).trans h₂)
      | inr d => cases d <;> contradiction
    | inr v =>
      cases d with
      | inl d =>
        cases d with
        | inl w =>
          have h₁ : C.tail v.val = w.val := Sum.inl.inj ha
          have h₂ : C.head v.val = B.parent w.val := Sum.inl.inj hb
          exact .inr (parallel_pair C v ((congrArg B.parent h₁).trans h₂.symm))
        | inr w => exact .inl (congrArg Sum.inl (congrArg Sum.inr (Subtype.ext (hn (Sum.inl.inj ha)))))
      | inr d =>
        cases d with
        | inl z => contradiction
        | inr w => exact (w.property ((hn (Sum.inl.inj ha)) ▸ v.property)).elim
  | inr e =>
    cases e with
    | inl z => exact .inl (hh z rfl)
    | inr v =>
      cases d with
      | inl d =>
        cases d with
        | inl w => contradiction
        | inr w => exact (v.property ((hn (Sum.inl.inj ha)).symm ▸ w.property)).elim
      | inr d =>
        cases d with
        | inl z => contradiction
        | inr w => exact .inl (congrArg Sum.inr (congrArg Sum.inr (Subtype.ext (hn (Sum.inl.inj ha)))))

end
end Gap.Links.Pieces.Bundle
