import Gap.LinksPhysical

/-!
# Pruned-tree orientation theorem, Section 13

The off-tree data need no choice of links, hubs, attachment roots or
orientation. The hypotheses are the tree embedding, the off-tree
components, the graph cut condition, and the list of sites to test.
The original graph on the tree vertices is augmented by only the
off-tree vertices used in the attaching trees.
-/

namespace Gap.Links.Pieces
open Finset Labelled Expansion
open scoped Classical
noncomputable section

variable {V W I K R : Type} {G : SimpleGraph W} {B : Tree V}
  {D : Pieces G V I K} {H : D.Centers B}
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

/-- The requested site has a child under it and a distinct physical
incidence in the same block. The other two kinds of requests are exactly
the nonroot internal and leaf tests. -/
def requested (D : Pieces G V I K) (B : Tree V) (u : V) : Kind K → Prop
  | .leaf => u ≠ B.root ∧ ¬ B.hasChild u
  | .internal => u ≠ B.root ∧ B.hasChild u
  | .site c =>
    (∃ v, v ≠ u ∧ B.parent v = u ∧ D.port (D.pos u) (D.pos v) = c) ∧
      ∃ y, G.Adj (D.pos u) y ∧ D.port (D.pos u) y ≠ c

lemma requested_valid (H : D.Centers B) (u : V) (k : Kind K) (h : D.requested B u k) :
    H.network.valid u k := by
  cases k with
  | leaf => exact h
  | internal => exact h
  | site c =>
    obtain ⟨⟨v,hv,hp,he⟩,h'⟩ := h
    exact ⟨⟨v,hv,hp,by unfold Network.site; rw [hp]; exact he⟩,h'⟩

theorem pruned [Fintype V] [Fintype W] [Fintype I] [Nontrivial V]
    (hg : TwoConnected G) (hn : 3 ≤ Fintype.card W)
    (hc : B.complete base kind)
    (hv : ∀ r, D.requested B (base r) (kind r))
    (htree : ∀ v, v ≠ B.root → G.Adj (D.pos v) (D.pos (B.parent v)))
    (hconn : ConnectedParts (fun z : D.Interior => z.fst) D.adjacent) :
    ∃ (H : D.Centers B) (C : Choice (B.tests H.network.site H.atEnd base kind) H.ends)
      (exit : I → V) (pin : C.Virtual (real C) → D.Interior) (root : I → D.Interior)
      (P : Forest (fun z : D.Interior => z.fst) root D.adjacent)
      (g : V ⊕ P.Vertex pin → ℕ),
      let p := Sum.elim D.pos (fun z : P.Vertex pin => z.val.snd.val)
      let a := expand (Choice.coreTail B C (real C)) (P.source pin (C.fromVirtual (real C)))
      let b := expand (Choice.coreHead B C (real C)) (P.target pin exit)
      noBridge a b ∧ (∀ e, G.Adj (p (a e)) (p (b e))) ∧ (∀ e, g (b e) < g (a e)) ∧
      (∀ v, v ≠ B.root → 1 ≤ (univ.filter fun e => a e = .inl v).card ∧
        (univ.filter fun e => a e = .inl v).card ≤ 2) ∧
      (∀ z : P.Vertex pin, ∃! e, a e = .inr z) ∧
      (∀ e, H.atEnd e.val.val (C.tail e.val) = D.port (D.pos (C.tail e.val)) (pin e).snd.val) := by
  obtain ⟨H⟩ := D.centers B hg
  obtain ⟨C,_,_,_,_⟩ := H.orient hg hn base kind (fun r => requested_valid H _ _ (hv r))
  obtain ⟨exit,pin,root,P,g,hb,he,hd,hu,hp⟩ := physical C hc htree hconn
  exact ⟨H,C,exit,pin,root,P,g,hb,he,hd,outlets C P pin,hu,hp⟩

end
end Gap.Links.Pieces
