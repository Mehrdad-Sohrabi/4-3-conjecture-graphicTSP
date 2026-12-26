import Gap.AdaptiveDeleteRing

/-! Two linked outlets at cubic sites, with no other effective site.
Both the separating-cut case and the marked core case are included. -/
noncomputable section

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}

lemma quiet_fork (hk : ¬ Contraction.Plain k)
    (hc : ∀ v : ↥(fiber k), C.Corner v.val → (neigh (inside k) v).card = 3)
    (dp : (neigh (inside k) p).card = 3) : CubicFork (inside k) p := by
  obtain ⟨x,hx,y,hy,hne,hu,hv⟩ := ring_pair (C:=C) hk p dp
  exact ⟨dp,x,y,hne,hu,hv,hc x (mem_filter.mp hx).2,hc y (mem_filter.mp hy).2⟩

theorem quiet_cubic (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hd : X.Down k)
    (hout : X.outs k = {i,j}) (hi : X.a i = p.val) (hj : X.a j = q.val) (hne : p ≠ q)
    (hl : X.Away k (C.owner (X.b i)) (C.owner (X.b j)))
    (dp : (neigh (inside k) p).card = 3) (dq : (neigh (inside k) q).card = 3)
    (hq : ∀ v, Inner p q v → ¬ X.Active k v.val) :
    X.pay k (base k) := by
  have hk := nonplain_ring k hr
  have hc (v : ↥(fiber k)) (hv : C.Corner v.val) : (neigh (inside k) v).card = 3 := by
    by_cases h : v = p
    · exact h.symm ▸ dp
    by_cases h' : v = q
    · exact h'.symm ▸ dq
    exact X.cubic_outside (X.active_corners ha) hne hq v hv h h'
  have hh (e) (he : e ∈ X.outs k) : X.a e = p.val ∨ X.a e = q.val := by
    rw [hout,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact .inl hi
    exact .inr hj
  rcases X.select_away (p:=p) (q:=q) hk hh with haway|⟨Z,hm,h₁,h₂,_⟩
  · exact X.pay_two_sites hr hex (fun v hv _ _ => hc v hv) haway hd hout hi hj hne hl hq
  have hq' (v : V) (hv : v ∈ Z) : ¬ X.Active k v :=
    hq ⟨v,hm.sub.1 hv⟩ ⟨fun he => h₁ (congrArg Subtype.val he ▸ hv),
      fun he => h₂ (congrArg Subtype.val he ▸ hv)⟩
  have hs := X.minimal_shore hm
  by_cases he : Removable (inside k) p ∨ Removable (inside k) q
  · have hp := X.linked_active C.subcubic (by rw [hout];simp) (by rw [hout];simp) hi hj hne hl
    apply X.strict_pay hd hout hi hj hne hp hq
    obtain ⟨x,y,a,b,hxy,ha,hb,hx,hy,hh⟩ := X.quiet_ends hr hex ha hm hq'
    have hp' : p ∉ Blocks.shore (fiber k) Z := mt Blocks.mem_shore.mp h₁
    have hq'' : q ∉ Blocks.shore (fiber k) Z := mt Blocks.mem_shore.mp h₂
    have hd' := (show Subcubic C.packing from C.subcubic).part (fiber k)
    rcases he with h|h
    · exact delete_strict hs hd' hp' hq'' hne dp h hxy ha hb hx hy hh
    exact Marked.switch (delete_strict hs hd' hq'' hp' hne.symm dq h hxy ha hb hx hy hh)
  obtain ⟨S,T,hs',ht',hdis,hps,hpt,hqs,hqt⟩ := two_rich hs.base (quiet_fork hk hc dp)
    (quiet_fork hk hc dq) (mt Or.inl he) (mt Or.inr he)
  obtain ⟨A,ha',ha₀⟩ := X.shrink_rich hk hs' hps
  obtain ⟨B,hb',hb₀⟩ := X.shrink_rich hk ht' hpt
  have hd' : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro v hv hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (ha' hv)
    exact disjoint_left.mp hdis hz (by simpa using hb' hw)
  exact X.quiet_disjoint hr hex ha hd hout hi hj hne hq ha₀ hb₀ hd'
    (fun h => hps (by simpa using ha' h)) (fun h => hpt (by simpa using hb' h))
    (fun h => hqs (by simpa using ha' h)) (fun h => hqt (by simpa using hb' h))

end Gap.Ear.Wiring

