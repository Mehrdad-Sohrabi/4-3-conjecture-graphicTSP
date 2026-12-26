import Gap.SourceComponentChoice

/-!
# Section 11 reduced to two explicit configurations

In a disconnected interior a component with at least three attachments
can supply the source. A terminal with two of these attachments is cubic
and therefore cannot be protected. In a connected interior the unresolved
two-attachment branch can meet only one outgoing site.
-/
noncomputable section
namespace Gap.Source
open Finset Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p c a x y : V} {C U Y : Finset V}
    {L : Exterior X V D} {d e : D}

theorem Slice.disconnected (h : Slice G p a U) (hg : Components G p a C L.Effective)
    (hn : ¬ Interior G p a) (hc : c ∈ U) (he : L.Effective c)
    (ha : Exit L a d) (hp : Exit L p e) (h₂ : 2 ≤ (neigh G a ∩ U).card) :
    (neigh G a).card = 3 ∧ TwoLaw G L p a d e := by
  obtain ⟨Y,hY,hy,hd⟩ := h.other hn
  obtain ⟨h₁,h₃⟩ := (h.rev.bounds hg.rev ⟨c,hc⟩ hY.rev hy hd).2.2 h₂
  obtain ⟨H,hh,i,hi,he,hU,hg',hi',ht⟩ := h.prepare hg hY hy hd hc he
  exact ⟨h₃,(hU.network hg' (Shore.down hg.cubic hh) hg.ne hi hi'
    (by rwa [ht]) he ha hp).mono hh⟩

/-- The ordinary exit is unprotected when it belongs to a cubic terminal.
The first alternative allows both exits to be reserved independently. -/
def Alternative (G : SimpleGraph V) (L : Exterior X V D) (p a : V) (d e : D) : Prop :=
  BothLaw G L p a d e ∨
  ((neigh G a).card = 3 ∧ TwoLaw G L p a d e) ∨
  ((neigh G p).card = 3 ∧ TwoLaw G L a p e d)

theorem Slice.rich (h : Slice G p a U) (hg : Components G p a C L.Effective)
    (hn : ¬ Interior G p a) (hc : c ∈ U) (he : L.Effective c)
    (ha : Exit L a d) (hp : Exit L p e) (h₃ : 3 ≤ Shore.d G U) :
    Alternative G L p a d e := by
  have hn' : ¬ Interior G a p := by
    intro h'
    exact hn (fun P hP i j hi hj =>
      h' P (fun u v hu hv => hP u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩)
        i j ⟨hi.2,hi.1⟩ ⟨hj.2,hj.1⟩)
  rw [h.boundary hg.ne] at h₃
  by_cases h₂ : 2 ≤ (neigh G a ∩ U).card
  · exact .inr (.inl (h.disconnected hg hn hc he ha hp h₂))
  exact .inr (.inr (h.rev.disconnected hg.rev hn' hc he hp ha (by omega)))

/-- Every vertex of a two-attachment component has internal degree two. -/
theorem Slice.thin {eff : V → Prop} (h : Slice G p a U) (hg : Components G p a C eff)
    (ht : Shore.d G U ≤ 2) (i : V) (hi : i ∈ U) : (neigh G i).card = 2 := by
  have hl := hg.base {i} i (mem_univ _) (mem_singleton_self _) p (mem_univ _)
    (by simp [(h.inside _ hi).1.symm])
  rw [Shore.singleton] at hl
  have hu : (neigh G i).card ≤ 3 := hg.cubic i
  by_contra hh
  have := hg.away U (fun h' => (h.inside _ h').1 rfl)
    (fun h' => (h.inside _ h').2 rfl) i hi (by omega)
  omega

theorem TwoInput.one_side (h : TwoInput G p a C L.Effective) (hl : L.Linked p a)
    (ha : Exit L a d) (hp : Exit L p e) (hn : ¬ Alternative G L p a d e)
    (hc : Inner p a c) (he : L.Effective c) :
    ∃ x ∈ C, ∃ Y, Branch G p a c x Y ∧ (∀ i ∈ Y, ¬ L.Effective i) ∧
      (((neigh G p ∩ Y).card = 2 ∧ (neigh G a ∩ Y).card = 0) ∨
       ((neigh G p ∩ Y).card = 0 ∧ (neigh G a ∩ Y).card = 2)) := by
  have hno : ¬ BothLaw G L p a d e := fun h => hn (.inl h)
  obtain ⟨x,hx,Y,hb,ht⟩ := h.branch hl ha hp hno hc he
  refine ⟨x,hx,Y,hb,h.inactive hl ha hp hno hb,?_⟩
  rw [contacts h.ne] at ht
  by_contra hh
  obtain ⟨h₅,hpa,h₃,_⟩ := h.remaining hl ha hp hno hc he
  obtain ⟨h1,h2⟩ := h.opposite h₃ he hpa ha hp hb
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
  rw [h.total,ite_eq_right hpa] at h₅
  have h₁ : (neigh G p).card ≤ 3 := h.cubic p
  have h₂ : (neigh G a).card ≤ 3 := h.cubic a
  by_cases heq : (neigh G a).card = 3
  · exact hn (.inr (.inl ⟨heq,h1⟩))
  exact hn (.inr (.inr ⟨by omega,h2⟩))

theorem Components.paths (h : Components G p a C L.Effective)
    (ha : Exit L a d) (hp : Exit L p e) (hn : ¬ Interior G p a)
    (hno : ¬ Alternative G L p a d e) (hs : Slice G p a U)
    (hc : c ∈ U) (he : L.Effective c) :
    (neigh G p ∩ U).card = 1 ∧ (neigh G a ∩ U).card = 1 ∧
      ∀ i ∈ U, (neigh G i).card = 2 := by
  have ht : Shore.d G U ≤ 2 := by
    by_contra! h'
    exact hno (hs.rich h hn hc he ha hp h')
  have hg := Shore.nonseparable h.base h.cubic
  have hl := card_pos.mpr (hs.attached hg h.ne ⟨_,hc⟩)
  have hr := card_pos.mpr (hs.rev.attached hg h.ne.symm ⟨_,hc⟩)
  refine ⟨?_,?_,hs.thin h ht⟩ <;> rw [hs.boundary h.ne] at ht <;> omega

end Gap.Source
