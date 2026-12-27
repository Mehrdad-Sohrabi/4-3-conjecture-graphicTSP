import Gap.EarPrunedThrough

/-! # Adding the internal test at noncut vertices -/
noncomputable section
namespace Gap.Links
open Finset
open scoped Classical
variable {V E U J R K : Type} {B : Tree V} {L : Ends V E}
  {base : R → V} {kind : R → Kind K} {site : V → K} {atEnd : E → V → K}

def Tree.Required (B : Tree V) (P : V → Prop) (base : R → V) (kind : R → Kind K) :=
  ∀ v, v ≠ B.root → ∃ r, base r = v ∧ kind r = (if B.hasChild v ∧ P v then .internal else .leaf)

def Tree.BypassFor (B : Tree V) (P : V → Prop) (p : V → U) (a b : J → U) :=
  ∀ k, k ≠ B.root → B.hasChild k → P k →
  ∃ w, w ≠ k ∧ B.parent w = k ∧
    ∀ c : U → Prop, (∀ e, a e ≠ p k → b e ≠ p k → (c (a e) ↔ c (b e))) →
      (c (p (B.parent k)) ↔ c (p w))

variable {P : V → Prop}

theorem Choice.covered_for (C : Choice (B.tests site atEnd base kind) L)
    (hc : B.Required P base kind) : B.covered C.tail C.head := by
  intro i hi
  obtain ⟨r,hr,hk⟩ := hc i hi
  obtain ⟨e,he⟩ := C.covers_test r
  have hin (w : V) (h : w ∈ (B.tests site atEnd base kind).lower r) : B.Below i w := by
    rw [← hr]; exact Tree.in_subtree h
  have hout (w : V) (ho : (B.tests site atEnd base kind).out r e.val w) :
      ¬ B.Below i w := by
    intro h
    have hlow := ho.1
    have hallow := ho.2
    change w ∉ B.shore site (base r) (kind r) at hlow
    change Tree.allowed atEnd (base r) (kind r) e.val w at hallow
    rw [hr,hk] at hlow hallow
    split at hlow <;> rename_i hcond
    · rw [ite_eq_left hcond] at hallow
      exact hlow ⟨h,hallow⟩
    · exact hlow h
  refine ⟨e,?_⟩
  rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact iff_of_true (hin _ h1) (hout _ h2)
  · exact iff_of_false (hout _ h2) (not_not.mpr (hin _ h1))

namespace Choice
variable (C : Choice (B.tests site atEnd base kind) L)

lemma required_cross (hc : B.Required P base kind) {k : V} (hn : k ≠ B.root) (ht : B.hasChild k) (hP : P k) :
    ∃ e : ↥C.chosen, ∃ x y,
      ((C.tail e = x ∧ C.head e = y) ∨ (C.head e = x ∧ C.tail e = y)) ∧
        B.Below k x ∧ x ≠ k ∧ ¬ B.Below k y := by
  obtain ⟨r,hr,hk⟩ := hc k hn
  rw [ite_eq_left (show B.hasChild k ∧ P k from ⟨ht,hP⟩)] at hk
  obtain ⟨e,he⟩ := C.covers_test r
  have hin (w : V) (h : w ∈ (B.tests site atEnd base kind).lower r) : B.Below k w ∧ w ≠ k := by
    change w ∈ B.shore site (base r) (kind r) at h
    rw [hr,hk] at h
    exact h
  have hout (w : V) (ho : (B.tests site atEnd base kind).out r e.val w) :
      ¬ B.Below k w := by
    change B.away site atEnd (base r) (kind r) e.val w at ho
    rw [hr,hk] at ho
    exact fun h => ho.1 ⟨h,ho.2⟩
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨e,_,_,.inl ⟨rfl,rfl⟩,(hin _ h₁).1,(hin _ h₁).2,hout _ h₂⟩
  exact ⟨e,_,_,.inr ⟨rfl,rfl⟩,(hin _ h₁).1,(hin _ h₁).2,hout _ h₂⟩

lemma bypass_for (hc : B.Required P base kind) {p : V → U} {a b : J → U}
    (ht : ∀ k, ∀ c : U → Prop, (∀ e, a e ≠ p k → b e ≠ p k → (c (a e) ↔ c (b e))) →
      ∀ u, u ≠ B.root → u ≠ k → B.parent u ≠ k → (c (p u) ↔ c (p (B.parent u))))
    (hl : ∀ k, ∀ c : U → Prop, (∀ e, a e ≠ p k → b e ≠ p k → (c (a e) ↔ c (b e))) →
      ∀ e, C.tail e ≠ k → C.head e ≠ k → (c (p (C.tail e)) ↔ c (p (C.head e)))) :
    B.BypassFor P p a b := by
  intro k hn hh hP
  obtain ⟨e,x,y,he,hx,hx',hy⟩ := C.required_cross hc hn hh hP
  obtain ⟨w,hw,hp,hb⟩ := hx.branch hx'
  have hwr : w ≠ B.root := by
    intro h
    rw [h,B.fixed] at hp
    exact hn hp.symm
  have hkw : ¬ B.Below w k := fun h =>
    (B.down w hwr).not_ge (hp.symm ▸ h.depth)
  refine ⟨w,hw,hp,?_⟩
  intro c h
  have hc := ht k c h
  have up (u : V) (hu : ¬B.Below k u) : c (p u) ↔ c (p B.root) := by
    induction u using WellFounded.induction (measure B.depth).wf with
    | h u ih =>
      by_cases hr : u = B.root
      · rw [hr]
      have hp : ¬ B.Below k (B.parent u) := fun hh => hu (hh.trans (B.parent_step _))
      exact (hc u hr (fun he => hu ⟨0,he⟩) (fun he => hp ⟨0,he⟩)).trans (ih _ (B.down _ hr) hp)
  have below (u : V) (hu : B.Below w u) : c (p u) ↔ c (p w) := by
    induction u using WellFounded.induction (measure B.depth).wf with
    | h u ih =>
      by_cases he : u = w
      · rw [he]
      have hr : u ≠ B.root := fun h => hwr (h ▸ hu : B.Below w B.root).at_root
      have hp := hu.parent he
      exact (hc u hr (fun h => hkw (h ▸ hu)) (fun h => hkw (h ▸ hp))).trans (ih _ (B.down _ hr) hp)
  have hy' : y ≠ k := fun h => hy ⟨0,h⟩
  have hp' : ¬ B.Below k (B.parent k) := fun h => (B.down k hn).not_ge h.depth
  refine (up _ hp').trans ((up _ hy).symm.trans (Iff.trans ?_ (below _ hb)))
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (hl k c h e hx' hy').symm
  exact hl k c h e hy' hx'

end Choice
open Expansion Labelled
variable {I Z : Type} {owner : Z → I} {root : I → Z} {A : Z → Z → Prop}
namespace Choice
variable {B : Tree V} {L : Ends V E} {base : R → V} {kind : R → Kind K}
  {site : V → K} {atEnd : E → V → K}
  {C : Choice (B.tests site atEnd base kind) L} {direct : ↥C.chosen → Prop}
  (S : C.Stars direct I) (D : Forest owner root A) (pin : C.Virtual direct → Z) (exit : I → V)

lemma Stars.bypass_for (hcomp : B.Required P base kind) (hp : ∀ e, owner (pin e) = S.index e)
    (hx : ∀ i, C.Exit (S.part i) (S.hub i) (exit i)) :
    B.BypassFor P Sum.inl
      (expand (coreTail B C direct) (D.source pin (C.fromVirtual direct)))
      (expand (coreHead B C direct) (D.target pin exit)) := by
  apply C.bypass_for hcomp
  · intro k c hc u hu hne hp
    exact hc (.inl (.inl ⟨u,hu⟩)) (mt Sum.inl.inj hne) (mt Sum.inl.inj hp)
  intro k c hc e ht hh
  by_cases he : direct e
  · exact hc (.inl (.inr ⟨e,he⟩)) (mt Sum.inl.inj ht) (mt Sum.inl.inj hh)
  let f : C.Virtual direct := ⟨e,he⟩
  let u := C.fromVirtual direct
  have hQ (j) (h₁ : D.source pin u j ≠ .inl k) (h₂ : D.target pin exit j ≠ .inl k) :
      c (D.source pin u j) ↔ c (D.target pin exit j) := hc (.inr j) h₁ h₂
  have edge (g : C.Virtual direct) (hne : C.tail g.val ≠ k) :
      c (.inl (C.tail g.val)) ↔ c (.inr (D.fromPin pin g)) :=
    hQ (.inr g) (mt Sum.inl.inj hne) (by simp [Forest.target])
  have color (g : C.Virtual direct) (hne : C.tail g.val ≠ k) :
      c (.inl (C.tail g.val)) ↔ D.shade pin c (S.index g) := by
    have h := D.tint pin exit u k c hQ (D.fromPin pin g)
    rw [show owner (D.fromPin pin g).val = S.index g from hp g] at h
    exact (edge g hne).trans h
  rcases (hx _).routes _ (S.mem f) with he|⟨d,hd,hhead,htail,_⟩
  · have he' : exit (owner (D.fromPin pin f).val) = C.head e :=
      (congrArg exit (hp f)).trans he.symm
    have h := D.leave pin exit u k c hQ (D.fromPin pin f) (he'.symm ▸ hh)
    rw [he'] at h
    exact (edge f ht).trans h
  obtain ⟨hd',hidx⟩ := (mem_filter.mp hd).2
  let g : C.Virtual direct := ⟨d,hd'⟩
  have htail' : C.tail g.val = C.head e := htail.trans hhead.symm
  have h := color g (htail'.symm ▸ hh)
  rw [htail',show S.index g = S.index f from hidx] at h
  exact (color f ht).trans h.symm

section Realization

variable [Fintype V] [Fintype Z]
  {C : Choice (B.tests site atEnd base kind) L} {direct : ↥C.chosen → Prop}
  (A : C.Stars direct I) (owner : Z → I) (pin : C.Virtual direct → Z) (Adj : Z → Z → Prop)

/-- Realize any choice of the attachment for each participating
non-exit vertex and any connected interior graphs on the off-tree pieces.
Every retained interior vertex has exactly one outgoing arc. The rank
orders the complete expanded graph, whose labels also satisfy noBridge. -/
theorem Stars.realize_for (hc : B.Required P base kind) (hp : ∀ e, owner (pin e) = A.index e)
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
  refine ⟨D,g,expanded_noBridge (C.covered_for hc) direct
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

end Choice
end Gap.Links
