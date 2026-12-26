import Gap.AdaptiveQuietTriple

/-! Two disjoint inactive shores pay for three exits even when
other vertices are effective. The site carrying the pair has
internal degree two and is charged two extra units. -/
noncomputable section

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}

variable {t : X.Wire}

theorem triple_disjoint (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hd : X.Down k)
    (hout : X.outs k = {i,j,t}) (hi : X.a i = p.val) (hj : X.a j = p.val) (ht : X.a t = q.val)
    (hne : p ≠ q) (dp : (neigh (inside k) p).card = 2)
    (hquietZ : ∀ v ∈ Z, ¬ X.Active k v) (hquietT : ∀ v ∈ T, ¬ X.Active k v)
    (hz : Narrow X.a X.b (fiber k) Z) (hT : Narrow X.a X.b (fiber k) T)
    (hdis : Disjoint Z T) (hpz : p.val ∉ Z) (hpt : p.val ∉ T) (hqz : q.val ∉ Z) (hqt : q.val ∉ T) :
    X.pay k (base k) := by
  have hk := nonplain_ring k hr
  have hmem := X.member k C.subcubic (three k hk)
  have hlev : ∀ v ∈ fiber k, ∀ w ∈ fiber k, X.level v = X.level w :=
    fun _ hv _ hw => X.level_eq k hv hw
  obtain ⟨s,hs,_⟩ := hz.branch
  obtain ⟨u,hu,_⟩ := hT.branch
  have hpq : p.val ≠ q.val := Subtype.val_injective.ne hne
  have hoff {U : Finset V} (h : Narrow X.a X.b (fiber k) U) (hp : p.val ∉ U) (hq : q.val ∉ U)
      (e) (he : X.a e ∈ U) : X.b e ∈ fiber k := by
    by_contra hb
    have he' : e ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,h.sub.1 he,hb⟩
    simp only [hout,mem_insert,mem_singleton] at he'
    grind
  have hport (v : V) (hv : v ∈ fiber k) (e) (he : e ∈ Missing.ports X.a X.b (fiber k) v) :
      (e = i ∧ v = p.val) ∨ (e = j ∧ v = p.val) ∨ (e = t ∧ v = q.val) := by
    obtain ⟨_,he,hb⟩ := mem_filter.mp he
    have he' : e ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,he.symm ▸ hv,hb⟩
    simp only [hout,mem_insert,mem_singleton] at he'
    grind
  apply two_split_capacity X.physical hd hlev hmem hz.sub.1 hT.sub.1 hdis hs q.property hqz hqt hpz hpt
    ⟨u,hu⟩ hz.size.le hT.size.le (hoff hT hpt hqt)
  · have ht' : t ∈ X.outs k := by simp [hout]
    apply card_eq_one.mpr
    refine ⟨t,Subset.antisymm ?_ (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨mem_univ _,ht,(mem_filter.mp ht').2.2⟩))⟩
    intro e he
    have := hport _ q.property _ he
    rw [mem_singleton]
    grind
  · intro v hv h₁
    by_cases h₂ : v = p.val
    · subst v
      rw [ite_eq_left rfl,← X.vertex_measure k Subset.rfl p,dp]
      have hsub : Missing.ports X.a X.b (fiber k) p.val ⊆ {i,j} := by
        intro e he
        have := hport _ p.property _ he
        rw [mem_insert,mem_singleton];grind
      have := (card_le_card hsub).trans card_le_two
      omega
    have hh : Missing.ports X.a X.b (fiber k) v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have := hport v hv _ he
      grind
    rw [hh,card_empty,add_zero,ite_eq_right h₂,add_zero]
    exact X.small k C.subcubic v hv
  · intro A D hf hdir f hdown
    have he := (crossing_out hf hz.sub.1 hdir (hoff hz hpz hqz)) |>.symm
    have hc : (outgoing A D Z).card = 2 := by rw [← he]; exact hz.size
    apply (X.quiet_bill hr hex ha hz hquietZ hf hdown (card_pos.mp (by rw [hc]; decide))).mono
    rw [hc];push_cast;linarith
  intro A D hf hu f hdown
  have hc := card_eq_one.mpr hu
  apply (X.quiet_bill hr hex ha hT hquietT hf hdown (card_pos.mp (by rw [hc]; decide))).mono
  rw [hc];push_cast;linarith

end Gap.Ear.Wiring
