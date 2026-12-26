import Gap.LinksAttach

/-!
# The oriented graph after replacing selected virtual links

Combine the three vertex tests with selection, the common order and
the expansion argument. The exit is chosen before rooting or pruning
the interior tree. No parity choices enter this construction.
-/

namespace Gap.Links.Choice

open Finset Labelled Expansion
open scoped Classical
noncomputable section

variable {V E I J R K Z : Type} {T : Tests V E R} {L : Ends V E}

variable (C : Choice T L) (direct : ↥C.chosen → Prop)

abbrev Virtual := {e : ↥C.chosen // ¬ direct e}
abbrev RealLink := {e : ↥C.chosen // direct e}

def fromVirtual (e : C.Virtual direct) := C.tail e.val
def toVirtual (e : C.Virtual direct) := C.head e.val

/-- Each virtual label belongs to exactly one star. Only the incidence
at the center is shared between virtual links in that star. -/
structure Stars (I : Type) where
  index : C.Virtual direct → I
  hub : I → V
  incident : ∀ e, C.fromVirtual direct e = hub (index e) ∨ C.toVirtual direct e = hub (index e)

variable {C direct} (A : C.Stars direct I)

def Stars.part (i : I) :=
  univ.filter fun e : ↥C.chosen => ∃ h : ¬ direct e, A.index ⟨e,h⟩ = i

lemma Stars.mem (e : C.Virtual direct) : e.val ∈ A.part (A.index e) :=
  mem_filter.mpr ⟨mem_univ _,e.property,rfl⟩

lemma Stars.star (i : I) : C.star (A.part i) (A.hub i) := by
  intro e he
  obtain ⟨h,rfl⟩ := (mem_filter.mp he).2
  exact A.incident ⟨e,h⟩

lemma Stars.exits (hn : T.prefixProperty) (ha : T.entrances) (f : V → ℕ)
    (hf : ∀ e, f (C.head e) < f (C.tail e)) :
    ∃ exit : I → V,
      (∀ i, C.Exit (A.part i) (A.hub i) (exit i)) ∧
      (∀ e, C.toVirtual direct e = exit (A.index e) ∨
        ∃ g, A.index g = A.index e ∧ C.fromVirtual direct g = C.toVirtual direct e) ∧
      (∀ e, f (exit (A.index e)) < f (C.fromVirtual direct e)) := by
  choose exit he using (fun i => C.star_exit hn ha (A.part i) (A.hub i) (A.star i))
  refine ⟨exit,he,?_,fun e => C.exit_earlier f hf (he _) _ (A.mem e)⟩
  intro e
  rcases (he _).routes e.val (A.mem e) with h | ⟨g,hg,hh,ht,_⟩
  · exact .inl h
  · obtain ⟨h',hg'⟩ := (mem_filter.mp hg).2
    exact .inr ⟨⟨g,h'⟩,hg',ht.trans hh.symm⟩

/-- Once the entry point of a star is fixed, it is attained by an
original endpoint of some selected virtual label of that star. -/
lemma Stars.exit_incident {i : I} {w : V} (hx : C.Exit (A.part i) (A.hub i) w)
    (hne : (A.part i).Nonempty) :
    ∃ e : C.Virtual direct, A.index e = i ∧ C.toVirtual direct e = w := by
  obtain ⟨e,he⟩ := hne
  rcases hx.routes e he with h | ⟨g,hg,_,_,ht⟩
  · obtain ⟨h',hi⟩ := (mem_filter.mp he).2
    exact ⟨⟨e,h'⟩,hi,h⟩
  · obtain ⟨h',hi⟩ := (mem_filter.mp hg).2
    exact ⟨⟨g,h'⟩,hi,ht⟩

variable {B : Tree V} {base : R → V} {kind : R → Kind K} {site : V → K}
  {atEnd : E → V → K}

def coreTail (B : Tree V) (C : Choice T L) (direct : ↥C.chosen → Prop) :
    B.Branch ⊕ C.RealLink direct → V := Sum.elim B.lowerEnd (fun e => C.tail e.val)

def coreHead (B : Tree V) (C : Choice T L) (direct : ↥C.chosen → Prop) :
    B.Branch ⊕ C.RealLink direct → V := Sum.elim B.upperEnd (fun e => C.head e.val)

section Realization

variable [Fintype V] [Fintype Z]
  {C : Choice (B.tests site atEnd base kind) L} {direct : ↥C.chosen → Prop}
  (A : C.Stars direct I) (owner : Z → I) (pin : C.Virtual direct → Z) (Adj : Z → Z → Prop)

/-- Realize any choice of the attachment for each participating
non-exit vertex and any connected interior graphs on the off-tree pieces.
Every retained interior vertex has exactly one outgoing arc. The rank
orders the complete expanded graph, whose labels also satisfy noBridge. -/
theorem Stars.realize (hc : B.complete base kind) (hp : ∀ e, owner (pin e) = A.index e)
    (hconn : ConnectedParts owner Adj) (hs : ∀ z w, Adj z w → Adj w z) :
    ∃ exit : I → V, (∀ i, C.Exit (A.part i) (A.hub i) (exit i)) ∧
    ∀ root : I → Z, (∀ i, owner (root i) = i) →
      ∃ (D : Forest owner root Adj) (g : V ⊕ D.Vertex pin → ℕ),
        let a := expand (coreTail B C direct) (D.source pin (C.fromVirtual direct))
        let b := expand (coreHead B C direct) (D.target pin exit)
        noBridge a b ∧ (∀ e, g (b e) < g (a e)) ∧
        (∀ z : D.Vertex pin, ∃! e, a e = .inr z) := by
  have hn := B.prefixProperty site atEnd base kind
  have ha := B.entrances site atEnd base kind
  let f := C.rank B.depth
  have hf := C.link_decreases ha B.depth
  obtain ⟨exit,hx,hh,hlt⟩ := A.exits hn ha f hf
  refine ⟨exit,hx,?_⟩
  intro root hr
  obtain ⟨D⟩ := forest_exists hconn hr hs
  obtain ⟨g,hg,hd⟩ := D.descending pin (C.fromVirtual direct) exit f (by
    intro e; rw [hp]; exact hlt e)
  refine ⟨D,g,expanded_noBridge (C.covered hc) direct
    (D.attached pin _ _ exit A.index hp hh),?_,?_⟩
  · rintro ((v|e)|j)
    · exact hg (B.parent v.val) v.val (C.parent_decreases B.depth (B.down _ v.property)
        (fun _ h => Tree.closed h (B.parent_step _)))
    · exact hg _ _ (hf e.val)
    · exact hd j
  · intro z
    refine ⟨.inr (.inl z),rfl,?_⟩
    rintro (x|w|e) he
    · contradiction
    · change Sum.inr (α := V) w = Sum.inr z at he
      rw [Sum.inr.inj he]
    · contradiction

end Realization

end
end Gap.Links.Choice
