import Gap.EarMultiDistinct

/-! # Expansion with the internal bypass retained

The pin and exit certificates are still available at the moment
the off-tree forest is built. At that point we can prove the bypass
in the expanded graph and keep it with the usual degree certificates.
-/
namespace Gap.Links.Pieces.Bundle
open Finset Labelled Expansion
open scoped Classical
noncomputable section

variable {V W I K R : Type} {G : SimpleGraph W} {B : Tree V}
  {D : Pieces G V I K} {par : W → W → Prop} {H : D.Bundle B par}
  {base : R → V} {kind : R → Kind K}

private lemma outlets [Fintype V] [Fintype W] [Fintype I]
    (C : Choice (B.tests H.network.site H.atEnd base kind) H.ends)
    {root : I → D.Interior} (P : Forest (fun z : D.Interior => z.fst) root D.adjacent)
    (pin : C.Virtual (real C) → D.Interior) (i : V) (hi : i ≠ B.root) :
    let a := expand (Choice.coreTail B C (real C)) (P.source pin (C.fromVirtual (real C)))
    1 ≤ (univ.filter fun e => a e = .inl i).card ∧
      (univ.filter fun e => a e = .inl i).card ≤ 2 := by
  let E := (B.Branch ⊕ C.RealLink (real C)) ⊕ P.Label pin
  let a : E → V ⊕ P.Vertex pin :=
    expand (Choice.coreTail B C (real C)) (P.source pin (C.fromVirtual (real C)))
  let S := univ.filter fun e => a e = .inl i
  let p : E := .inl (.inl ⟨i,hi⟩)
  let m : ↥C.chosen → E := fun e => if h : real C e then .inl (.inr ⟨e,h⟩)
    else .inr (.inr ⟨e,h⟩)
  have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have ht (e : E) (he : e ∈ S) (hne : e ≠ p) : ∃ f, C.tail f = i ∧ m f = e := by
    have he' := (mem_filter.mp he).2
    rcases e with ((v|d)|(z|d))
    · exact (hne (congrArg Sum.inl (congrArg Sum.inl (Subtype.ext (Sum.inl.inj he'))))).elim
    · exact ⟨d.val,Sum.inl.inj he',by simp only [m,dite_eq_left d.property]⟩
    · contradiction
    · exact ⟨d.val,Sum.inl.inj he',by simp only [m,dite_eq_right d.property]⟩
  have hn := C.unique_tail (B.prefixProperty H.network.site H.atEnd base kind)
  have h1 : (S.erase p).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro e he f hf
    obtain ⟨u,hu,hu'⟩ := ht e (mem_erase.mp he).2 (mem_erase.mp he).1
    obtain ⟨v,hv,hv'⟩ := ht f (mem_erase.mp hf).2 (mem_erase.mp hf).1
    exact hu'.symm.trans ((congrArg m (hn (hu.trans hv.symm))).trans hv')
  have h2 : 0 < S.card := card_pos.mpr ⟨p,hp⟩
  rw [card_erase_of_mem hp] at h1
  change 1 ≤ S.card ∧ S.card ≤ 2
  omega

theorem pruned [Fintype V] [Fintype W] [Fintype I]
    (hg : G.Connected) (hs : Redundant G par)
    (hc : B.Required (fun v => Contraction.Noncut G (D.pos v)) base kind)
    (hv : ∀ r, base r ≠ B.root ∧ kind r = (if B.hasChild (base r) ∧
      Contraction.Noncut G (D.pos (base r)) then .internal else .leaf))
    (htree : ∀ v, v ≠ B.root → G.Adj (D.pos v) (D.pos (B.parent v)))
    (hconn : ConnectedParts (fun z : D.Interior => z.fst) D.adjacent) :
    ∃ (H : D.Bundle B par) (C : Choice (B.tests H.network.site H.atEnd base kind) H.ends)
      (exit : I → V) (pin : C.Virtual (real C) → D.Interior) (root : I → D.Interior)
      (P : Forest (fun z : D.Interior => z.fst) root D.adjacent)
      (g : V ⊕ P.Vertex pin → ℕ),
      let p := Sum.elim D.pos (fun z : P.Vertex pin => z.val.snd.val)
      let a := expand (Choice.coreTail B C (real C)) (P.source pin (C.fromVirtual (real C)))
      let b := expand (Choice.coreHead B C (real C)) (P.target pin exit)
      B.BypassFor (fun v => Contraction.Noncut G (D.pos v)) Sum.inl a b ∧ noBridge a b ∧ (∀ e, G.Adj (p (a e)) (p (b e))) ∧ (∀ e, g (b e) < g (a e)) ∧
      (∀ v, v ≠ B.root → 1 ≤ (univ.filter fun e => a e = .inl v).card ∧
        (univ.filter fun e => a e = .inl v).card ≤ 2) ∧
      (∀ z : P.Vertex pin, ∃! e, a e = .inr z) ∧
      (∀ e, H.atEnd e.val.val (C.tail e.val) = D.port (D.pos (C.tail e.val)) (pin e).snd.val) := by
  obtain ⟨H⟩ := D.bundle B par hg
  have hall (r : R) : H.network.crosses (base r) (kind r) := by
    rw [(hv r).2]
    exact H.cover hs _ (hv r).1 (htree _ (hv r).1)
  obtain ⟨C,_,_,_,_⟩ := B.orient_tests (L:=H.ends) H.network.site H.atEnd base kind hall
  choose pin hp ha hport using (fun e => incidence C e _ (.inl rfl))
  obtain ⟨exit,hx,hex⟩ := (stars C).realize_for (fun z : D.Interior => z.fst) pin D.adjacent
    hc hp hconn (fun _ _ h => ⟨h.1.symm,h.2.symm⟩)
  choose root hr hroot using exit_point C hx
  obtain ⟨P,g,hb,hd,hu⟩ := hex root hr
  refine ⟨H,C,exit,pin,root,P,g,(stars C).bypass_for P pin exit hc hp hx,hb,?_,hd,outlets C P pin,hu,hport⟩
  rintro ((v|e)|(z|e))
  · exact htree _ v.property
  · exact real_adj C e
  · let p := Sum.elim D.pos (fun z : P.Vertex pin => z.val.snd.val)
    change G.Adj z.val.snd.val (p (P.target pin exit (.inl z)))
    rcases P.physical pin z exit with he | ⟨w,he,_,hadj,_⟩
    · rw [he]
      have hw : z.val = root z.val.fst := by
        by_contra h
        simp [Forest.target,h] at he
      have hz := (hroot z.val.fst).symm
      rw [← hw] at hz
      exact hz
    · rw [he]; exact hadj.2
  · exact ha e

end
end Gap.Links.Pieces.Bundle
