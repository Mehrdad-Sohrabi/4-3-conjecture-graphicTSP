import Gap.LinksRealize

/-!
# Physical realization of a pruned tree and its selected links

The result accepts an arbitrary host embedding of a pruned rooted tree,
the off-tree components, and incidence labels. It produces the oriented
labelled graph after replacing the virtual stars. All selected edges are
host edges, the graph is bridgeless, the rank is strictly descending,
and every retained off-tree vertex has exactly one outgoing edge.
-/

namespace Gap.Links.Pieces

open Finset Labelled Expansion
open scoped Classical
noncomputable section

variable {V W I K R : Type} {G : SimpleGraph W} {B : Tree V}
  {D : Pieces G V I K} {H : D.Centers B}

abbrev Interior (D : Pieces G V I K) := Σ i, ↥(D.off i)

def adjacent (D : Pieces G V I K) (z w : D.Interior) : Prop :=
  z.fst = w.fst ∧ G.Adj z.snd.val w.snd.val

variable {T : Tests V H.Label R} (C : Choice T H.ends)

def real (e : ↥C.chosen) : Prop := ∃ p, e.val = .inl p

private lemma virtual_exists (e : C.Virtual (real C)) : ∃ p, e.val.val = .inr p := by
  cases h : e.val.val with
  | inl p => exact (e.property ⟨p,h⟩).elim
  | inr p => exact ⟨p,rfl⟩

def label (e : C.Virtual (real C)) : H.Virtual := (virtual_exists C e).choose

private lemma end_order (e : C.Virtual (real C)) :
    ((label C e).val.2.1 = C.tail e.val ∧ H.hub (label C e).val.1 = C.head e.val) ∨
    ((label C e).val.2.1 = C.head e.val ∧ H.hub (label C e).val.1 = C.tail e.val) := by
  have hj := C.joins e.val
  rw [(virtual_exists C e).choose_spec] at hj
  exact hj

def stars : C.Stars (real C) I where
  index e := (label C e).val.1
  hub := H.hub
  incident e := by
    rcases end_order C e with h | h
    · exact .inr h.2.symm
    · exact .inl h.2.symm

lemma real_adj (e : C.RealLink (real C)) :
    G.Adj (D.pos (C.tail e.val)) (D.pos (C.head e.val)) := by
  obtain ⟨p,hp⟩ := e.property
  have hj := C.joins e.val
  rw [hp] at hj
  change (p.val.1 = C.tail e.val ∧ p.val.2 = C.head e.val) ∨
    (p.val.1 = C.head e.val ∧ p.val.2 = C.tail e.val) at hj
  rcases hj with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [← h1,← h2]; exact p.property.1
  · rw [← h1,← h2]; exact p.property.1.symm

/-- Use the actual attachment already specified by the virtual label,
with the same attachment whenever the hub is used. -/
lemma incidence (e : C.Virtual (real C)) (v : V) (hv : C.tail e.val = v ∨ C.head e.val = v) :
    ∃ z : D.Interior, z.fst = (stars C).index e ∧ G.Adj (D.pos v) z.snd.val ∧
      H.atEnd e.val.val v = D.port (D.pos v) z.snd.val := by
  have hj := end_order C e
  have h : v = (label C e).val.2.1 ∨ v = H.hub (label C e).val.1 := by grind
  have he : e.val.val = .inr (label C e) := (virtual_exists C e).choose_spec
  rcases h with rfl | rfl
  · exact ⟨⟨_,(label C e).val.2.2,(label C e).property.1⟩,rfl,(label C e).property.2.1,
      by rw [he]; simp [Centers.atEnd]⟩
  · exact ⟨⟨_,_,H.inside (label C e).val.1⟩,rfl,H.attached _,
      by rw [he]; exact H.fixed_hub _⟩

lemma exit_point {exit : I → V}
    (hx : ∀ i, C.Exit ((stars C).part i) ((stars C).hub i) (exit i)) (i : I) :
    ∃ z : D.Interior, z.fst = i ∧ G.Adj (D.pos (exit i)) z.snd.val := by
  rcases (hx i).chosen with he | ⟨e,he,_,h'⟩
  · exact ⟨⟨_,_,H.inside i⟩,rfl,by rw [he]; exact H.attached i⟩
  obtain ⟨h,he⟩ := (mem_filter.mp he).2
  obtain ⟨z,hz,hp,_⟩ := incidence C ⟨e,h⟩ _ (.inr h')
  exact ⟨z,hz.trans he,hp⟩

variable {base : R → V} {kind : R → Kind K}

theorem physical [Fintype V] [Fintype W] [Fintype I]
    (C : Choice (B.tests H.network.site H.atEnd base kind) H.ends)
    (hc : B.complete base kind) (htree : ∀ v, v ≠ B.root → G.Adj (D.pos v) (D.pos (B.parent v)))
    (hconn : ConnectedParts (fun z : D.Interior => z.fst) D.adjacent) :
    ∃ (exit : I → V) (pin : C.Virtual (real C) → D.Interior) (root : I → D.Interior)
      (P : Forest (fun z : D.Interior => z.fst) root D.adjacent)
      (g : V ⊕ P.Vertex pin → ℕ),
      let p := Sum.elim D.pos (fun z : P.Vertex pin => z.val.snd.val)
      let a := expand (Choice.coreTail B C (real C)) (P.source pin (C.fromVirtual (real C)))
      let b := expand (Choice.coreHead B C (real C)) (P.target pin exit)
      noBridge a b ∧ (∀ e, G.Adj (p (a e)) (p (b e))) ∧ (∀ e, g (b e) < g (a e)) ∧
      (∀ z : P.Vertex pin, ∃! e, a e = .inr z) ∧
      (∀ e, H.atEnd e.val.val (C.tail e.val) = D.port (D.pos (C.tail e.val)) (pin e).snd.val) := by
  choose pin hp ha hport using (fun e => incidence C e _ (.inl rfl))
  obtain ⟨exit,hx,hex⟩ := (stars C).realize (fun z : D.Interior => z.fst) pin D.adjacent
    hc hp hconn (fun _ _ h => ⟨h.1.symm,h.2.symm⟩)
  choose root hr hroot using exit_point C hx
  obtain ⟨P,g,hb,hd,hu⟩ := hex root hr
  refine ⟨exit,pin,root,P,g,hb,?_,hd,hu,hport⟩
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
