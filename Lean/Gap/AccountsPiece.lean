import Gap.AccountsMeasure

/-! # Strict saving in a minimal two-edge shore that is not a cycle -/
namespace Gap.Cover.Augmentation
attribute [local instance 2500] SetLike.instFintype
set_option maxHeartbeats 850000
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Slots Shore
variable {Z : Finset V}

lemma narrow_piece (hm : Narrow (a H.links) (b H.links) (fiber k) Z)
    (x y : ↥Z) (hne : x ≠ y)
    (hx : (Missing.inner (a H.links) (b H.links) Z x.val).card = 2)
    (hy : (Missing.inner (a H.links) (b H.links) Z y.val).card = 2)
    (heq : ∀ v ∈ Z, v ≠ x.val → v ≠ y.val →
      Missing.inner (a H.links) (b H.links) Z v = H.inn k v) :
    Source.Piece (Blocks.part C.packing Z) x y := by
  have hk : ¬Contraction.Plain k :=
    fun h => hne (Subtype.ext (h _ _ (mem_fiber.mp (hm.sub.1 x.property))
      (mem_fiber.mp (hm.sub.1 y.property))))
  have hst := hm.sturdy (sturdy_of_member (H.member k hk) (three k hk))
  have sub (S : Finset ↥Z) : S.image Subtype.val ⊆ Z := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact v.property
  refine ⟨hne,?_,Subcubic.part (show Subcubic C.packing from C.subcubic) _,
    (H.vertex_measure k hm.sub.1 x).trans hx,(H.vertex_measure k hm.sub.1 y).trans hy,?_⟩
  · intro S i _ hi j _ hj
    rw [H.cut_measure k hm.sub.1]
    exact hst _ ⟨sub S,fun h => hj (by simpa using h j.property)⟩
      ⟨i.val,mem_image_of_mem _ hi⟩
  intro S hxs hys i hi hh
  rw [H.cut_measure k hm.sub.1]
  let T := S.image Subtype.val
  have he (v) (hv : v ∈ T) : Missing.inner (a H.links) (b H.links) Z v = H.inn k v :=
    heq v (sub S hv) (fun e => hxs (by simpa [T,e] using hv)) (fun e => hys (by simpa [T,e] using hv))
  have hl : T ⊂ Z := ⟨sub S,fun h => hxs (by simpa [T] using h x.property)⟩
  have hi' : i.val ∈ T := mem_image_of_mem _ hi
  rw [H.vertex_measure k hm.sub.1,he _ hi'] at hh
  apply le_trans (hm.minimal T hl ⟨i.val,hi',hh⟩)
  apply card_le_card
  intro e hf
  obtain ⟨_,ha,hb,hsep⟩ := mem_filter.mp hf
  have hu : ∃ v ∈ T, a H.links e = v ∨ b H.links e = v := by
    by_cases h : a H.links e ∈ T
    · exact ⟨_,h,.inl rfl⟩
    exact ⟨_,not_not.mp (mt hsep.mpr h),.inr rfl⟩
  obtain ⟨v,hv,hv'⟩ := hu
  have hh' : e ∈ H.inn k v := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv'⟩,ha,hb⟩
  rw [← he v hv] at hh'
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh').2.1,(mem_filter.mp hh').2.2,hsep⟩

lemma strict_in_host {x y : ↥Z} (hs : Source.Strict (Blocks.part C.packing Z) x y) :
    StrictPair G Z x y := by
  obtain ⟨c,o,hc,ho,hcost⟩ := hs
  have hg : Blocks.part C.packing Z ≤ Blocks.part G Z := fun _ _ h => C.packing_host h
  rw [Fintype.card_coe] at hcost
  exact ⟨c,o,hc.mono hg,⟨ho.symm,fun i j h => ho.supp _ _ (mt (@hg i j) h),ho.odd,ho.conn⟩,hcost⟩

theorem strict_cut (hs : H.ThinSites k) {T : Finset V}
    (ht : T ⊆ fiber k) (hl : H.plan.lower k ∉ T)
    (hb : Branching (a H.links) (b H.links) (fiber k) T)
    (hc : (crosses (a H.links) (b H.links) (fiber k) T).card ≤ 2)
    (ho : ∀ e, a H.links e ∈ T → b H.links e ∈ fiber k)
    (ha : H.SmallContacts k T)
    (hn : ∀ Z ⊆ T, Narrow (a H.links) (b H.links) (fiber k) Z →
      Branching (a H.links) (b H.links) Z Z) :
    H.fitsGate k (H.allowanceCost k 0) := by
  apply H.price_cut k hs ht hl hb hc ho ha
  intro Z hz hm _ x y hne hx hy heq _
  apply strict_in_host (C:=C)
  apply (H.narrow_piece k hm x y hne hx hy heq).strict
  obtain ⟨v,hv,h₃⟩ := hn Z hz hm
  exact ⟨⟨v,hv⟩,(H.vertex_measure k hm.sub.1 ⟨v,hv⟩).trans h₃⟩

end
end Gap.Cover.Augmentation
