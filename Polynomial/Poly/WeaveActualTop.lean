import Poly.WeaveActualPorts

/-! # Determining the two sites from the outgoing labels -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Poly.Weave Poly.Kernel Poly.Weave.Hybrid Gap.Labelled
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}
    {v : Fin n} {a b : ↥(fiber k)}

theorem exposed (ha : X.Active k v) (hv : v ∈ fiber k) (ho : X.OnlyOut k) :
    v ∈ (X.outs k).image X.a := by
  obtain ⟨_,f,_,_,_,hf,_,hu,_⟩ := ha
  have hj : f ∈ boundaryAt X k v := mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,hu.imp And.left And.left⟩, of_decide_eq_false hf⟩
  exact mem_image.mpr ⟨f,boundary_out hv ho hj⟩

theorem two_starts (hm : Normal X r) (ho : X.OnlyOut k)
    (hs : ((X.outs k).image X.a).card = 2) :
    ∃ a b, ActivePair X k a b ∧ (X.outs k).image X.a = {a.val,b.val} := by
  obtain ⟨x,y,hxy,hxy'⟩ := card_eq_two.mp hs
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ (X.outs k).image X.a from by simp [hxy'])
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (show y ∈ (X.outs k).image X.a from by simp [hxy'])
  let a : ↥(fiber k) := ⟨X.a i,(mem_filter.mp hi).2.1⟩
  let b : ↥(fiber k) := ⟨X.a j,(mem_filter.mp hj).2.1⟩
  have hn : a ≠ b := fun h => hxy (congrArg Subtype.val h)
  have hl := hm.2.2.2.1 k
  refine ⟨a,b,⟨hn,X.linked_active C.subcubic hi hj rfl rfl hn (hl _ hi _ hj),
    X.linked_active C.subcubic hj hi rfl rfl hn.symm (hl _ hj _ hi),?_⟩,hxy'⟩
  intro v hv ha hb h
  have hh := exposed h hv ho
  rw [hxy',mem_insert,mem_singleton] at hh
  exact hh.elim ha hb

theorem ActivePair.corners (hp : ActivePair X k a b) (hm : Normal X r)
    (he : (X.outs k).image X.a = {a.val,b.val}) (hz : C.allowance k = 0) :
    X.EffectiveCorners k := by
  intro v hv hc hd
  rcases hm.2.2.1.off hz v hv hc hd with h|h
  · rw [he,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact hp.2.1
    exact hp.2.2.1
  exact h

theorem ring_due (hm : Normal X r) (hk : k ≠ r) (ho : X.OnlyOut k)
    (hr : C.RingMember k) (hz : C.allowance k = 0)
    (hs : ((X.outs k).image X.a).card = 2)
    (hb : (X.outs k).card ≤ 2 ∨ CanHold X k ∧ (X.outs k).card ≤ 3)
    (hc : ∀ a b : ↥(fiber k), (X.outs k).image X.a = {a.val,b.val} →
      ThinPair (C:=C) k a b ∨ NoSplit (C:=C) k a b) :
    PairDue X r k := by
  obtain ⟨a,b,ha,he⟩ := two_starts hm ho hs
  have hd := down hm.1 hm.2.1 k
  have hl : (X.outs k).card ≤ 3 := by rcases hb with ht|⟨_,ht⟩ <;> omega
  have hx : ¬ C.Exceptional k := by
    intro h
    have := C.exceptional_allowance h
    omega
  exact ⟨a,b,ThreeExit ho hd hl ha,
    .inr ⟨.inr (.inr ⟨hr,hx,ha.corners hm he hz,hc a b he⟩),top_demand hk hb⟩⟩

end Poly.Layout.Physical
