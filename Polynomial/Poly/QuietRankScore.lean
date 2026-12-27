import Poly.QuietRankSites
import Poly.TrimRemain

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Gap.Links Gap.Labelled Gap.Circle.Stem Gap.Slots Poly.Weave
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece}
  {p q c x : ↥(fiber k)} {s : Trio}

variable {R : X.Wire → Prop} [DecidablePred R] {A B : Subtype R → Fin n}
    {f : Fin n → ℕ} {J : SimpleGraph ↥(fiber k)} {b : ℕ}

set_option maxHeartbeats 900000 in
theorem stage_score (hu : RedDepart X r k p q) (hne : p ≠ q)
    (hc : RedCandidate X k p q c) (hx : RedCandidate X k p q x)
    (hf : StageOrder J p q c x (fun i => f i.val))
    (ht : ((neigh J c).card = 2 ∧ (neigh J x).card = 2) ∨ (1 ≤ b ∧ c=x))
    (hd : ∀ e, ¬R e → X.a e ∈ fiber k ∧ X.b e ∈ fiber k)
    (hm : Separation.Nonseparable (induced (leftAt X R) (rightAt X R) (fiber k)))
    (he : ∀ i : ↥(fiber k), (Missing.inner (leftAt X R) (rightAt X R) (fiber k) i.val).Nonempty ∧
      (Missing.inner (leftAt X R) (rightAt X R) (fiber k) i.val).card ≤ 3)
    (hh : ∀ i, (Missing.ports (leftAt X R) (rightAt X R) (fiber k) i).card =
      (Missing.ports X.a X.b (fiber k) i).card)
    (hi : ∀ i : ↥(fiber k), (Missing.inner (leftAt X R) (rightAt X R) (fiber k) i.val).card =
      (neigh J i).card)
    (hq : 2 ≤ (neigh J q).card)
    (hflip : Flip (leftAt X R) (rightAt X R) A B (fiber k))
    (hdesc : ∀ e, A e ∈ fiber k → B e ∈ fiber k → f (B e) < f (A e))
    (hor : ∀ u v : ↥(fiber k), J.Adj u v → f v.val < f u.val →
      ∃ e, A e = u.val ∧ B e = v.val)
    (hmid : ((exits A q.val).filter fun e => B e ∈ fiber k).card ≤ 1) :
    (∀ i ∈ fiber k, exits A i ≠ ∅) ∧ ∀ P : Fin n → Finset (Subtype R),
      (∀ v ∈ fiber k, Mandate.Best (leftAt X R) (rightAt X R) v (exits A v) (P v)) →
      Mandate.bill (fiber k) A P ≤ 2 * (fiber k).card + (C.allowance k + b) := by
  let a := leftAt X R
  let z := rightAt X R
  let I := Missing.inner a z (fiber k)
  let O := Missing.ports a z (fiber k)
  have hl (e : Subtype R) : a e ≠ z e := (X.physical e.val).ne
  obtain ⟨_,_,_,h₁,hr⟩ := hu.2.2.resolve_left hne
  have hq₁ : (O q.val).card = 1 := (hh _).trans h₁
  have hp : O p.val ≠ ∅ := by
    intro hx
    exact hr (hu.1.endOk.mpr (card_eq_zero.mp ((hh _).symm.trans (card_eq_zero.mpr hx))))
  constructor
  · intro v hv
    by_cases h₀ : v = p.val
    · subst v
      exact ne_empty_iff_nonempty.mpr ((ne_empty_iff_nonempty.mp hp).mono (stage_ports hflip _))
    by_cases h₂ : v = q.val
    · subst v
      have hpos : (O q.val).Nonempty := card_pos.mp (by omega)
      exact ne_empty_iff_nonempty.mpr (hpos.mono (stage_ports hflip _))
    let u : ↥(fiber k) := ⟨v,hv⟩
    obtain ⟨y,hy,hy'⟩ := hf.below u (mt (congrArg Subtype.val) h₀) (mt (congrArg Subtype.val) h₂)
    obtain ⟨e,he,_⟩ := hor u y hy hy'
    exact ne_empty_iff_nonempty.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  intro P hP
  have hcost (v : Fin n) (hv : v ∈ fiber k) :
      Mandate.units (exits A v) (P v) ≤ 2 + if v = c.val then b else 0 := by
    by_cases h₀ : v = p.val
    · subst v
      have hp' : exits A p.val = O p.val := by
        refine Subset.antisymm ?_ (stage_ports hflip _)
        intro e he
        have ha := (mem_filter.mp he).2
        have h₃ : B e ∉ fiber k := by
          intro hb
          have ht := hdesc e (ha.symm ▸ p.property) hb
          rw [ha] at ht
          have hne' : (⟨B e,hb⟩ : ↥(fiber k)) ≠ p := fun h =>
            ht.ne (congrArg f (congrArg Subtype.val h))
          exact (hf.sink _ hne').not_gt ht
        exact mem_filter.mpr ⟨mem_univ _,by
          have hf' := hflip e
          change a e = p.val ∧ z e ∉ fiber k
          change (A e = a e ∧ B e = z e) ∨
            (A e = z e ∧ B e = a e ∧ a e ∈ fiber k ∧ z e ∈ fiber k) at hf'
          grind⟩
      apply le_trans _ (Nat.le_add_right _ _)
      apply stage_two (hP _ hv)
      · rw [hp',hh]
        exact hu.1.cap
      rw [hp']
      exact fun hp₂ => port_remains (p:=p) hd hm he (hu.1.pair ((hh _).symm.trans hp₂))
    obtain ⟨hsub,hcard⟩ := stage_filter hflip hv
    by_cases h₂ : v = q.val
    · subst v
      apply le_trans _ (Nat.le_add_right _ _)
      refine stage_proper hflip hl hm hv (hcard.trans
        (Nat.add_le_add hmid hq₁.le)) ⟨hsub,?_⟩ hq₁.le (hP _ hv)
      intro h'
      have hle := (card_le_card h').trans hmid
      rw [hflip.inner_eq,hi q] at hle
      omega
    let u : ↥(fiber k) := ⟨v,hv⟩
    have ho : O v = ∅ := by
      rw [← card_eq_zero,hh,hu.1.alone _ hv h₀ h₂,card_empty]
    by_cases hh' : u = c ∧ 1 ≤ b
    · have h₃ : exits A v ⊆ I v := by
        rw [show Missing.ports (leftAt X R) (rightAt X R) (fiber k) v = ∅ from ho,
          card_empty,add_zero] at hcard
        rw [← eq_of_subset_of_card_le (filter_subset _ _) hcard]
        rw [hflip.inner_eq] at hsub
        exact hsub
      have h₄ := stage_three hflip hl hm hv h₃ (he u).2 (hP _ hv)
      have hv' : v = c.val := congrArg Subtype.val hh'.1
      rw [ite_eq_left hv']
      exact h₄.trans (Nat.add_le_add_left hh'.2 2)
    apply le_trans _ (Nat.le_add_right _ _)
    apply stage_inward hflip hl hm hv ho (he u).2 (hP _ hv)
    by_cases hcx : u = c ∨ u = x
    · have ht' := ht.resolve_right (fun hh => hh' ⟨hcx.elim id (fun h => h.trans hh.2.symm),hh.1⟩)
      right
      have hactive : X.Active k u.val :=
        hcx.elim (fun h => h.symm ▸ hc.2.2) (fun h => h.symm ▸ hx.2.2)
      refine ⟨(hi u).trans ?_,inner_remains (p:=u) hd hm he hactive⟩
      exact hcx.elim (fun h => h.symm ▸ ht'.1) (fun h => h.symm ▸ ht'.2)
    obtain ⟨y,hy,hy'⟩ := hf.above u (mt (congrArg Subtype.val) h₀) (mt (congrArg Subtype.val) h₂)
      (mt Or.inl hcx) (mt Or.inr hcx)
    obtain ⟨e,h₃,h₄⟩ := hor y u hy.symm hy'
    exact .inl ⟨e,h₄,h₃.symm ▸ y.property⟩
  refine (sum_le_sum hcost).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm,Finset.sum_ite_eq' (fiber k) c.val]
  rw [ite_eq_left c.property]
  exact Nat.add_le_add_left (Nat.le_add_left _ _) _

end Poly.Layout.Physical.Remote
