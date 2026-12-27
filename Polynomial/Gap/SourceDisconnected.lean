import Gap.SourcePathDeletion

/-!
# All cases of Section 11 with disconnected interior

Designate a as an ordinary exit. If the roles are exchanged, p is
proved cubic, so this does not try to free a protected pair.
-/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p c a x y : V} {C U Y : Finset V}
    {L : Exterior X V D} {d e : D}

theorem Components.path (h : Components G p a C L.Effective)
    (ha : Exit L a d) (hp : Exit L p e) (hn : ¬ Interior G p a)
    (hno : ¬ Alternative G L p a d e) (hs : Slice G p a U)
    (hc : c ∈ U) (he : L.Effective c) : TwoLaw G L p a d e := by
  obtain ⟨hu,hv,ht⟩ := h.paths ha hp hn hno hs hc he
  have h₂ := ht _ hc
  have hb := Shore.nonseparable h.base h.cubic
  have htp : Shore.d G U = 2 := by rw [hs.boundary h.ne,hu,hv]
  by_cases hda : (neigh G a).card = 2
  · exact two_sites hb h.cubic he h₂ hda (hs.inside _ hc).1 (hs.inside _ hc).2.symm
      h.ne.symm ha hp
  have h₃ : (neigh G a).card = 3 := by
    have hl := h.base {a} a (mem_univ _) (mem_singleton_self _) p (mem_univ _)
      (by simp [h.ne])
    rw [Shore.singleton] at hl
    have hu : (neigh G a).card ≤ 3 := h.cubic a
    omega
  obtain ⟨i,hi,j,hj,hij,hai,haj⟩ := h.pair a h₃
  have ex : ∃ x ∈ C, x ∉ U ∧ G.Adj a x := by
    by_cases hiu : i ∈ U
    · refine ⟨j,hj,?_,haj⟩
      intro hju
      exact hij (card_le_one.mp hv.le _ (mem_inter.mpr ⟨mem_neigh.mpr hai,hiu⟩)
        _ (mem_inter.mpr ⟨mem_neigh.mpr haj,hju⟩))
    exact ⟨i,hi,hiu,hai⟩
  obtain ⟨x,hx,hxu,hax⟩ := ex
  by_cases hxp : x = p
  · subst x
    obtain ⟨Y,hy,hY,hd⟩ := hs.other hn
    exact hs.reduce_a h hc he h₂ ha hp h₃ hxu hax
      (hs.drop_direct hy hd h ⟨_,hc⟩ hY h₃ hax)
  have hxi : Inner p a x := ⟨hxp,hax.ne.symm⟩
  obtain ⟨Y,hy,hxy⟩ := Slice.exists_of_inner G hxi
  have hd := hs.separate hy hxy hxu
  by_cases hx₂ : (neigh G x).card = 2
  · have he' := h.active x hx hx₂
    obtain ⟨h₁,h₂,_⟩ := h.paths ha hp hn hno hy hxy he'
    exact hs.two_paths hy hd h hc hxy he he' htp
      (by rw [hy.boundary h.ne,h₁,h₂]) ha hp
  have hx₃ : (neigh G x).card = 3 := by
    have hl := h.base {x} x (mem_univ _) (mem_singleton_self _) p (mem_univ _)
      (by simp [hxi.1.symm])
    rw [Shore.singleton] at hl
    have hu : (neigh G x).card ≤ 3 := h.cubic x
    omega
  have hty := h.away Y (fun hi => (hy.inside _ hi).1 rfl)
    (fun hi => (hy.inside _ hi).2 rfl) x hxy hx₃
  have hya := hs.two_attachments hy hd h ⟨_,hc⟩ ⟨_,hxy⟩ htp hty h₃
  have hdel := (hy.delete h hs ⟨_,hc⟩ hd.symm hxy hx₃ hax.symm
    (.inr ⟨fun h => h.2 rfl,hya⟩)).2.1
  have heq : breakAt G x a = breakAt G a x := by
    ext u v
    simp only [breakAt]
    tauto
  rw [heq] at hdel
  exact hs.reduce_a h hc he h₂ ha hp h₃ hxu hax hdel

/-- If the ordinary exit is a, the other exit may be protected.
The reversed option can be used only when p has degree three. -/
def Realizable (G : SimpleGraph V) (L : Exterior X V D) (p a : V) (d e : D) : Prop :=
  TwoLaw G L p a d e ∨ ((neigh G p).card = 3 ∧ TwoLaw G L a p e d) ∨ BothLaw G L p a d e

omit [Fintype X] in
theorem Alternative.realizable (h : Alternative G L p a d e) : Realizable G L p a d e := by
  unfold Alternative at h
  unfold Realizable
  tauto

theorem Components.disconnected (h : Components G p a C L.Effective)
    (ha : Exit L a d) (hp : Exit L p e) (hn : ¬ Interior G p a)
    (hc : Inner p a c) (he : L.Effective c) : Realizable G L p a d e := by
  by_cases hno : Alternative G L p a d e
  · exact hno.realizable
  obtain ⟨U,hs,hcu⟩ := Slice.exists_of_inner G hc
  exact .inl (h.path ha hp hn hno hs hcu he)

/-- The only possible obstruction is a branch with two attachments
to the same exit and no effective vertex in that branch. -/
theorem Components.obstruction (h : Components G p a C L.Effective)
    (hl : L.Linked p a) (ha : Exit L a d) (hp : Exit L p e)
    (hc : Inner p a c) (he : L.Effective c) (hn : ¬ Realizable G L p a d e) :
    Interior G p a ∧ (neigh G c).card = 3 ∧ ¬ G.Adj p a ∧
    ∃ x ∈ C, ∃ Y, Branch G p a c x Y ∧ (∀ i ∈ Y, ¬ L.Effective i) ∧
      (((neigh G p ∩ Y).card = 2 ∧ (neigh G a ∩ Y).card = 0) ∨
       ((neigh G p ∩ Y).card = 0 ∧ (neigh G a ∩ Y).card = 2)) := by
  have hi : Interior G p a := by by_contra h'; exact hn (h.disconnected ha hp h' hc he)
  have ht := h.joined hi ⟨_,hc,he⟩
  obtain ⟨_,hpa,h₃,_⟩ := ht.remaining hl ha hp (fun h' => hn (.inr (.inr h'))) hc he
  exact ⟨hi,h₃,hpa,ht.one_side hl ha hp (fun h' => hn h'.realizable) hc he⟩

end Gap.Source
