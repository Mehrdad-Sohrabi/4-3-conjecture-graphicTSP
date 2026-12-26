import Gap.AdaptiveShoreBill

/-! Two disjoint, inactive shores fund two distinct cubic outlets. -/
noncomputable section

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}

lemma shrink_rich {U : Finset ↥(fiber k)} (hk : ¬ Contraction.Plain k)
    (hu : Rich (inside k) U) (hp : p ∉ U) :
    ∃ Z ⊆ U.image Subtype.val, Narrow X.a X.b (fiber k) Z := by
  obtain ⟨hh,i,hi,hc⟩ := hu
  rw [X.vertex_measure k Subset.rfl] at hc
  rw [X.cut_measure k Subset.rfl] at hh
  have hst := sturdy_of_member (X.member k C.subcubic (three k hk)) (three k hk)
  have h₁ : U.image Subtype.val ⊂ fiber k :=
    ⟨by intro v hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact i.property,
      fun he => hp (by simpa using he p.property)⟩
  exact select_narrow hst h₁ ⟨i.val,mem_image_of_mem _ hi,hc⟩ hh.le

theorem quiet_disjoint (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hd : X.Down k)
    (hout : X.outs k = {i,j}) (hi : X.a i = p.val) (hj : X.a j = q.val) (hne : p ≠ q)
    (hq : ∀ v, Inner p q v → ¬ X.Active k v.val)
    (hz : Narrow X.a X.b (fiber k) Z) (ht : Narrow X.a X.b (fiber k) T)
    (hdis : Disjoint Z T) (hpz : p.val ∉ Z) (hpt : p.val ∉ T) (hqz : q.val ∉ Z) (hqt : q.val ∉ T) :
    X.pay k (base k) := by
  have hk := nonplain_ring k hr
  have hmem := X.member k C.subcubic (three k hk)
  have hlev : ∀ v ∈ fiber k, ∀ w ∈ fiber k, X.level v = X.level w :=
    fun _ hv _ hw => X.level_eq k hv hw
  obtain ⟨s,hs,_⟩ := hz.branch
  obtain ⟨u,hu,_⟩ := ht.branch
  have hne' : X.a i ≠ X.a j := by rw [hi,hj];exact Subtype.val_injective.ne hne
  have h₀ : outgoing X.a X.b (fiber k) = {i,j} := hout
  have hport (v : V) (hv : v ∈ fiber k) := two_ports h₀ hne' v hv
  have hoff {U : Finset V} (h : Narrow X.a X.b (fiber k) U) (hp : p.val ∉ U) (hq : q.val ∉ U)
      (e) (he : X.a e ∈ U) : X.b e ∈ fiber k := by
    by_contra hb
    have he' : e ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,h.sub.1 he,hb⟩
    rw [hout,mem_insert,mem_singleton] at he'
    grind
  have hquiet {U : Finset V} (h : Narrow X.a X.b (fiber k) U) (hp : p.val ∉ U) (hu : q.val ∉ U)
      (v) (hv : v ∈ U) : ¬ X.Active k v :=
    hq ⟨v,h.sub.1 hv⟩ ⟨fun he => hp (congrArg Subtype.val he ▸ hv),
      fun he => hu (congrArg Subtype.val he ▸ hv)⟩
  apply two_split X.physical hd hlev hmem hz.sub.1 ht.sub.1 hdis hs p.property hpz hpt hqz hqt
    ⟨u,hu⟩ hz.size.le ht.size.le (hoff ht hpt hqt) (X.small k C.subcubic)
  · have hi' : i ∈ X.outs k := by simp [hout]
    exact le_antisymm (hport _ p.property).2 (card_pos.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi,(mem_filter.mp hi').2.2⟩⟩)
  · intro v hv h₁
    by_cases h₂ : v = q.val
    · rw [ite_eq_left h₂]; exact (hport v hv).2
    have hh : Missing.ports X.a X.b (fiber k) v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := (hport v hv).1 he
      rw [mem_insert,mem_singleton] at h
      have := (mem_filter.mp he).2.1
      grind
    rw [hh,card_empty]
    exact Nat.zero_le _
  · intro A D hf hdir f hdown
    have he := (crossing_out hf hz.sub.1 hdir (hoff hz hpz hqz)) |>.symm
    have hc : (outgoing A D Z).card = 2 := by rw [← he]; exact hz.size
    apply (X.quiet_bill hr hex ha hz (hquiet hz hpz hqz) hf hdown (card_pos.mp (by rw [hc]; decide))).mono
    rw [hc];push_cast;linarith
  intro A D hf hu f hdown
  have hc := card_eq_one.mpr hu
  apply (X.quiet_bill hr hex ha ht (hquiet ht hpt hqt) hf hdown (card_pos.mp (by rw [hc]; decide))).mono
  rw [hc];push_cast;linarith

end Gap.Ear.Wiring
