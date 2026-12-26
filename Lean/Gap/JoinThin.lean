import Gap.JoinCheap

/-! # Two degree-two sites, one of which is already protected -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}
    {p q : ↥(fiber k)} {i j t : ↥X.labels}
variable {Y D : Type} [Fintype Y] [DecidableEq Y] [Fintype D]
  {L : Exterior Y ↥(fiber k) D} {d e : D}

theorem thin_estimate (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (ha : X.EffectiveCorners k) (hne : p ≠ q) (dq : (neigh (inside k) q).card = 2)
    (hl : L.Linked p q) (hp : Exit L p e) (hq : Exit L q d)
    (he : ∀ v, Inner p q v → (L.Effective v ↔ X.Active k v.val))
    (hoff : ∃ v, Inner p q v ∧ L.Effective v)
    (hsite : ∀ e ∈ X.outs k, X.a e = p.val ∨ X.a e = q.val) :
    Estimate (inside k) L p q d e := by
  unfold Estimate
  intro Y₁ F₁ fy dy ff l r y j h₁ h₂' h₃
  have hk := nonplain_ring k hr
  have hn : 3 ≤ Fintype.card ↥(fiber k) := by rw [Fintype.card_coe];exact three k hk
  have h₂ := member_twoConnected C.subcubic k
  have hs := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hc := X.export_active ha hne hl he
  rcases X.select_away (p:=p) (q:=q) hk hsite with h|⟨Z,hm,hp',hq',_⟩
  · exact Source.mobile_two (V:=↥(fiber k)) (D:=D) (X:=Y) (G:=inside k) (L:=L)
      (h₂.connected hn) (h₂.bridgeless hn) hs (ring_pair (C:=C) hk) hc
      (ring_triangle hr hex) h hne hl hq hp hoff l r y j h₁ h₂' h₃
  let T := Blocks.shore (fiber k) Z
  have hz : MinimalShore (inside k) T := X.minimal_shore hm
  have hpT : p ∉ T := mt Blocks.mem_shore.mp hp'
  have hqT : q ∉ T := mt Blocks.mem_shore.mp hq'
  have sub {H : SimpleGraph ↥(fiber k)} (hh : H ≤ inside k) : (neigh H q).card ≤ 2 :=
    (card_le_card (show neigh H q ⊆ neigh (inside k) q from
      fun _ hu => mem_neigh.mpr (hh (mem_neigh.mp hu)))).trans dq.le
  by_cases hot : ∃ v ∈ T, L.Effective v
  · obtain ⟨H,hh,hg,c,hc',hd,he'⟩ := hz.prepare hs (ring_pair (C:=C) hk) (fun i _ => hc i) hot
    exact mobile_reduced hg (Shore.down hs hh) hh hd (sub hh) he'
      ⟨ne_of_mem_of_not_mem hc' hpT,ne_of_mem_of_not_mem hc' hqT⟩ hne hq hp l r y j h₁ h₂' h₃
  have hq' := X.exported_quiet hr hex ha hm hp' hq' he (by
    intro v hv hv'
    let z : ↥(fiber k) := ⟨v,hm.sub.1 hv⟩
    have hx : z ∈ T := Blocks.mem_shore.mpr hv
    exact hot ⟨z,hx,(he _ ⟨ne_of_mem_of_not_mem hx hpT,ne_of_mem_of_not_mem hx hqT⟩).mpr hv'⟩)
  refine (Estimate.patch hq' hs hpT hqT hne hq ?_ e) l r y j h₁ h₂' h₃
  obtain ⟨x,_,_⟩ := hq'.terms
  obtain ⟨H,hh,hg,c,hc',hd,_⟩ := hz.prepare (A:=fun _ => True) hs (ring_pair (C:=C) hk)
    (fun _ _ _ _ => trivial) ⟨x.val,x.property,trivial⟩
  exact ⟨H,hh,Source.base (hg.connected hn) (hg.bridgeless hn),c,hd,
    ne_of_mem_of_not_mem hc' hpT,fun h => (h hc').elim,fun _ => sub hh⟩

end Gap.Ear.Wiring
