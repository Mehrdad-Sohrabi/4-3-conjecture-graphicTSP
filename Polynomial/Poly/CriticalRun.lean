import Poly.InsideBlocker

/-! # Pricing a protected triple with both entrances occupied

The interior gate schedule observes both active vertices even when incoming
wires meet both sites. This gives level three. The remaining deficit is at
most one unit and can be covered by surplus from another terminal piece.
-/

namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k r : C.Piece} {a b : ↥(fiber k)} {v : Fin n}

theorem protected_level (hm : Normal X r) (ht : X.ProtectedTriple k)
    (hz : C.allowance k = 0) (hs : (activeVertices X k).card ≤ 2) :
    InternalLevel X k 3 := by
  have hl := hm.2.2.2.1 k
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
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨b.property,hb⟩))) (by rw [card_pair hne]; exact hs)
  have hp : ActivePair X k a b := by
    refine ⟨hn,ha,hb,?_⟩
    intro y hy h₁ h₂ hh
    have : y ∈ activeVertices X k := mem_filter.mpr ⟨hy,hh⟩
    rw [ht,mem_insert,mem_singleton] at this
    exact this.elim h₁ h₂
  have hi : (X.outs k).image X.a = {a.val,b.val} := by
    simp [a,b,ho,← he]
  have hx : ¬ C.Exceptional k := fun h => by have := C.exceptional_allowance h; omega
  have ht' : (neigh (Contraction.inside k) a).card = 2 := by
    rw [X.vertex_measure k Subset.rfl a]
    exact Mandate.fixed_degree X hsite
  have hh : ¬ TwinBarrier (C:=C) k a b := fun h => by have := h.1; omega
  exact ⟨a,b,hp.isolated,.inr ⟨rfl,.inl (ring_run_supply hr hx (hp.corners hm hi hz) hp hh)⟩⟩

def TripleDebt (X : Wiring C.packing G) (r k : C.Piece) :=
  ¬InternalDue X r k ∧ X.ProtectedTriple k ∧ C.allowance k = 0 ∧
    (activeVertices X k).card ≤ 2

def Backer (X : Wiring C.packing G) (r k : C.Piece) :=
  ∃ m, InternalLevel X k m ∧ internalDemand X r k < C.allowance k + m

theorem offered_root_backer (hm : Normal X r) (ho : RingOffer X r r) : Backer X r r := by
  obtain ⟨a,b,hp,hh,_⟩ := ho
  exact ⟨3,⟨a,b,hp.isolated,.inr ⟨rfl,.inl hh⟩⟩,by simp [internalDemand,hm.1]⟩

theorem TripleDebt.level (hm : Normal X r) (ht : TripleDebt X r k) :
    InternalLevel X k 3 ∧ internalDemand X r k ≤ C.allowance k + 3 + 1 := by
  refine ⟨protected_level hm ht.2.1 ht.2.2.1 ht.2.2.2,?_⟩
  have he := (Mandate.hold_triple (hm.2.2.2.1 k) ht.2.1).2
  unfold internalDemand
  by_cases h : k = r
  · subst k
    simp [hm.1]
  rw [ite_eq_right h]
  omega

end Poly.Layout.Physical
