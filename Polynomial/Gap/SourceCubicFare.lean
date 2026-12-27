import Gap.SourceColdCase

/-! Two linked cubic exits at a nonexceptional ring member, with
arbitrary other effective sites and arbitrary two-edge shores. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}

theorem cubic_fare (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hd : X.Down k)
    (hout : X.outs k = {i,j}) (hi : X.a i = p.val) (hj : X.a j = q.val) (hne : p ≠ q)
    (hp : (neigh (inside k) p).card = 3) (hq : (neigh (inside k) q).card = 3)
    (hl : X.Away k (C.owner (X.b i)) (C.owner (X.b j))) :
    X.Accountable k ∅ (base k) := by
  have he (v : ↥(fiber k)) (_ : Inner p q v) :
      (X.face k).Effective v ↔ X.Active k v.val :=
    ⟨X.active_face C.subcubic, X.face_active v.property⟩
  by_cases hoff : ∃ v, Inner p q v ∧ (X.face k).Effective v
  · have heq : i ≠ j := fun h => hne (Subtype.ext (hi.symm.trans ((congrArg X.a h).trans hj)))
    obtain ⟨e,rfl,hpe,hte⟩ := X.face_exit (show i ∈ X.outs k by simp [hout])
    obtain ⟨d,rfl,hqd,htd⟩ := X.face_exit (show j ∈ X.outs k by simp [hout])
    have hp' : Exit (X.face k) p e := ⟨hpe.incident,hpe.site.trans (Subtype.ext hi)⟩
    have hq' : Exit (X.face k) q d := ⟨hqd.incident,hqd.site.trans (Subtype.ext hj)⟩

    have hlink : (X.face k).Linked p q := ⟨e,d,_,_,hp'.site,hq'.site,hte,htd,hl⟩
    rcases X.obstacle_or_quote hr hex ha hne hq hlink hp' hq' he hoff with h|h
    · obtain ⟨Z,hpz,hqz,hz,_⟩ := h.core
      have hk := nonplain_ring k hr
      have hs := (show Subcubic C.packing from C.subcubic).part (fiber k)
      by_cases hrp : Removable (inside k) p
      · obtain ⟨x,_⟩ := hz.terms
        have hh := Start.removable (act:=(X.face k).Effective) hz.shore ⟨_,x.property⟩ hs
          hqz hpz hp hrp (ring_pair (C:=C) hk)
        rw [pair_comm] at hout
        exact .inr (X.fare_patch hd hout hj hi hne.symm hz hqz hpz hh)
      have hc (i : ↥(fiber k)) (hi : C.Corner i.val) : (neigh (inside k) i).card = 3 := by
        by_cases hip : i = p
        · rwa [hip]
        by_cases hiq : i = q
        · rwa [hiq]
        have hu : Inner p q i := ⟨hip,hiq⟩
        by_contra hh
        have h₂ := X.degree_range k hk i.val i.property
        rw [X.vertex_measure k Subset.rfl] at hh
        exact hh ((X.vertex_measure k Subset.rfl i).symm.trans
          (h.high _ hu ((he i hu).mpr (ha _ i.property hi (h₂.resolve_right hh)))).1)
      have ht := two_rich hz.shore.base (quiet_fork hk hc hp) (quiet_fork hk hc hq) hrp h.fixed
      obtain ⟨S,T,h₁,h₂,hS,hT,hdis,hs₁,ht₁,hs₂,ht₂⟩ := X.local_pair hr he h ht
      exact .inl (X.two_quiet hr hex ha hd hout hi hj hne h₁ h₂ hS hT hdis hs₁ ht₁ hs₂ ht₂)
    exact .inr (@fare_of_quote V _ _ G C X k p q d e hd hout hi hj heq h)
  left
  exact X.quiet_cubic hr hex ha hd hout hi hj hne hl hp hq
    (fun v hv h => hoff ⟨v,hv,(he v hv).mpr h⟩)

end Gap.Ear.Wiring
