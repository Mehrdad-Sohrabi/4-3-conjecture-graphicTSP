import Poly.RingRunBranches

/-! # The protected pair plus one further exit

With two active sites, just one of them free of entrances suffices to
observe the marginal in the external schedule.
-/
namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k r : C.Piece} {a b : ↥(fiber k)} {v : Fin n}

def Entrance (X : Wiring C.packing G) (k : C.Piece) (v : Fin n) :=
  ∃ e, X.b e = v ∧ X.a e ∉ fiber k

theorem clear_visible (hd : X.Down k) (hv : v ∈ activeVertices X k)
    (hs : (X.outs k).card ≤ 3) (hh : ∃ e ∈ X.outs k, X.a e ≠ v)
    (h : ¬ Entrance X k v) : Detectable X k v := by
  obtain ⟨hv,ha⟩ := mem_filter.mp hv
  have he (e) (he : e ∈ boundaryAt X k v) : e ∈ X.outs k ∧ X.a e = v := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp he
    have hb : X.b e ∉ fiber k := by
      intro hb
      apply hn
      refine mem_filter.mpr ⟨hi,?_,hb⟩
      rcases (mem_filter.mp hi).2 with h'|h'
      · exact h'.symm ▸ hv
      exact by_contra fun h'' => h ⟨e,h',h''⟩
    have ht := (mem_filter.mp hi).2.resolve_right (fun h => hb (h.symm ▸ hv))
    exact ⟨mem_filter.mpr ⟨mem_univ _,ht.symm ▸ hv,hb⟩,ht⟩
  obtain ⟨f,hf,hh⟩ := hh
  apply visible ha
  · have hsub : boundaryAt X k v ⊆ (X.outs k).erase f := by
      intro e hi
      exact mem_erase.mpr ⟨fun h => hh (h ▸ (he _ hi).2),(he _ hi).1⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hf] at this
    omega
  intro e hi
  obtain ⟨ho,ht⟩ := he e hi
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ho
  exact mem_filter.mpr ⟨mem_univ _,ht,ht ▸ hd e h₁ h₂⟩

theorem triple_due (hm : Normal X r) (hk : k ≠ r) (ht : X.ProtectedTriple k)
    (hz : C.allowance k = 0) (hs : (activeVertices X k).card = 2)
    (h : ¬ ∀ v ∈ activeVertices X k, Entrance X k v) :
    PairDue X r k := by
  have hl := hm.2.2.2.1 k
  obtain ⟨hc,h₃⟩ := Mandate.hold_triple hl ht
  obtain ⟨hd,hr,e,d,f,ho,_,he,hne,hsite⟩ := ht
  have hie : e ∈ X.outs k := by simp [ho]
  have hif : f ∈ X.outs k := by simp [ho]
  let a : ↥(fiber k) := ⟨X.a e,(mem_filter.mp hie).2.1⟩
  let b : ↥(fiber k) := ⟨X.a f,(mem_filter.mp hif).2.1⟩
  have hn : a ≠ b := fun h => hne (congrArg Subtype.val h)
  have ha : X.Active k a.val :=
    X.linked_active C.subcubic hie hif rfl rfl hn (hl _ hie _ hif)
  have hb : X.Active k b.val :=
    X.linked_active C.subcubic hif hie rfl rfl hn.symm (hl _ hif _ hie)
  have ht : activeVertices X k = {a.val,b.val} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨a.property,ha⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨b.property,hb⟩))) (by rw [hs,card_pair hne])
  have hp : ActivePair X k a b := by
    refine ⟨hn,ha,hb,?_⟩
    intro y hy h₁ h₂ hh
    have : y ∈ activeVertices X k := mem_filter.mpr ⟨hy,hh⟩
    rw [ht,mem_insert,mem_singleton] at this
    exact this.elim h₁ h₂
  have hi : (X.outs k).image X.a = {a.val,b.val} := by
    simp [a,b,ho,← he]
  have hm' : Detectable X k a.val ∨ Detectable X k b.val := by
    push Not at h
    obtain ⟨v,hv,hv'⟩ := h
    have hv'' := hv
    rw [ht,mem_insert,mem_singleton] at hv''
    rcases hv'' with rfl|rfl
    · exact .inl (clear_visible hd hv h₃ ⟨f,hif,hne.symm⟩ hv')
    exact .inr (clear_visible hd hv h₃ ⟨e,hie,hne⟩ hv')
  have hx : ¬ C.Exceptional k := fun h => by have := C.exceptional_allowance h; omega
  have ht' : (neigh (Contraction.inside k) a).card = 2 := by
    rw [X.vertex_measure k Subset.rfl a]
    exact Mandate.fixed_degree X hsite
  exact ⟨a,b,⟨hn,hp.2.2.2,hm'⟩,.inr ⟨.inr (.inr ⟨hr,hx,hp.corners hm hi hz,
    .inl (.inl ht')⟩),top_demand hk (.inr ⟨hc,h₃⟩)⟩⟩

end Poly.Layout.Physical
