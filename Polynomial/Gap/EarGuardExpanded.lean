import Gap.EarGuardStars

/-! # Simultaneous internal and site bypasses on the expanded network -/
namespace Gap.Links.Pieces
open Finset Labelled Expansion
open scoped Classical
noncomputable section

variable {V W I K R : Type} {G : SimpleGraph W} {B : Tree V}
  {D : Pieces G V I K} {H : D.Centers B}
  {base : R → V} {kind : R → Kind K}

private lemma protected_outlets [Fintype V] [Fintype W] [Fintype I]
    (C : Choice (B.tests H.network.site (B.mark H.network.site H.ends) base kind) H.ends)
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
  have hn := C.unique_tail (B.prefixProperty H.network.site (B.mark H.network.site H.ends) base kind)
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

theorem pruned_guard [Fintype V] [Fintype W] [Fintype I] [Nontrivial V]
    (hg : TwoConnected G) (hn : 3 ≤ Fintype.card W)
    (hc : B.complete base kind)
    (d : V)
    (hv : ∀ r, B.Duties (fun i => D.port (D.pos (B.parent i)) (D.pos i)) d (base r) (kind r))
    (hsite : ∀ u c, B.Duties (fun i => D.port (D.pos (B.parent i)) (D.pos i)) d u (.site c) →
      ∃ r, base r = u ∧ kind r = .site c)
    (htree : ∀ v, v ≠ B.root → G.Adj (D.pos v) (D.pos (B.parent v)))
    (hconn : ConnectedParts (fun z : D.Interior => z.fst) D.adjacent) :
    ∃ (H : D.Centers B) (C : Choice (B.tests H.network.site (B.mark H.network.site H.ends) base kind) H.ends)
      (exit : I → V) (pin : C.Virtual (real C) → D.Interior) (root : I → D.Interior)
      (P : Forest (fun z : D.Interior => z.fst) root D.adjacent)
      (g : V ⊕ P.Vertex pin → ℕ),
      let p := Sum.elim D.pos (fun z : P.Vertex pin => z.val.snd.val)
      let a := expand (Choice.coreTail B C (real C)) (P.source pin (C.fromVirtual (real C)))
      let b := expand (Choice.coreHead B C (real C)) (P.target pin exit)
      B.Bypass Sum.inl a b ∧ B.Guard H.network.site d Sum.inl a b ∧ noBridge a b ∧ (∀ e, G.Adj (p (a e)) (p (b e))) ∧ (∀ e, g (b e) < g (a e)) ∧
      (∀ v, v ≠ B.root → 1 ≤ (univ.filter fun e => a e = .inl v).card ∧
        (univ.filter fun e => a e = .inl v).card ≤ 2) ∧
      (∀ z : P.Vertex pin, ∃! e, a e = .inr z) := by
  obtain ⟨H⟩ := D.centers B hg
  obtain ⟨C,_,_,_,_⟩ := B.orient_tests H.network.site (B.mark H.network.site H.ends) base kind
    (L:=H.ends) (fun r => H.network.guarded hg hn (hv r))
  choose pin hp ha hport using (fun e => incidence C e _ (.inl rfl))
  obtain ⟨exit,hx,hex⟩ := (stars C).realize (fun z : D.Interior => z.fst) pin D.adjacent
    hc hp hconn (fun _ _ h => ⟨h.1.symm,h.2.symm⟩)
  choose root hr hroot using exit_point C hx
  obtain ⟨P,g,hb,hd,hu⟩ := hex root hr
  refine ⟨H,C,exit,pin,root,P,g,(stars C).bypass P pin exit hc hp hx,
    (stars C).guard P pin exit hsite hp hx,hb,?_,hd,protected_outlets C P pin,hu⟩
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
end Gap.Links.Pieces
