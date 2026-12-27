import Poly.TrimBonus
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}
open Gap.Slots
variable {p q c : ↥(fiber k)} {s : Trio} {B : X.Wire → Prop} [DecidablePred B]

set_option maxHeartbeats 600000 in
theorem kept_target_with (hu : ExitShape X r k p q) (hc : RedCandidate X k p q c)
    (bonus : ℕ) (H : Finset (Fin n)) (hH : H ⊆ fiber k) (hcard : H.card ≤ C.allowance k + bonus)
    (hd : ∀ e, ¬B e → X.a e ∈ fiber k ∧ X.b e ∈ fiber k)
    (hm : Separation.Nonseparable (induced (leftAt X B) (rightAt X B) (fiber k)))
    (he : ∀ i : ↥(fiber k), (Missing.inner (leftAt X B) (rightAt X B) (fiber k) i.val).Nonempty ∧
      (Missing.inner (leftAt X B) (rightAt X B) (fiber k) i.val).card ≤ 3)
    (hh : ∀ i, (Missing.ports (leftAt X B) (rightAt X B) (fiber k) i).card =
      (Missing.ports X.a X.b (fiber k) i).card)
    (hc₁ : c.val ∉ H → (Missing.inner (leftAt X B) (rightAt X B) (fiber k) c.val).card = 2)
    (hq : p ≠ q → q.val ∉ H → (Missing.inner (leftAt X B) (rightAt X B) (fiber k) q.val).card = 2) :
    Mandate.Target (leftAt X B) (rightAt X B) (fiber k) (decide (k = r)) (limit r k + 2 * bonus) := by
  let a := leftAt X B
  let b := rightAt X B
  let I := Missing.inner a b (fiber k)
  let O := Missing.ports a b (fiber k)
  have hl (e : X.Wire) := (X.physical e).ne
  have hp : k = r ↔ O p.val = ∅ := by
    exact hu.endOk.trans (card_eq_zero.symm.trans ((congrArg (· = 0) (hh p.val).symm).to_iff.trans card_eq_zero))
  have hsrc : O c.val = ∅ := by
    rw [← card_eq_zero,hh,hu.alone _ c.property (mt Subtype.ext hc.1) (mt Subtype.ext hc.2.1),card_empty]
  have h₁ (ht : c.val ∉ H) : (I c.val).card = 2 ∧
      Safe a b c.val (fun e => decide (e ∈ I c.val)) := by
    refine ⟨hc₁ ht,?_⟩
    exact inner_remains (p:=c) hd hm he hc.2.2
  have hv (i) (hi : i ∈ fiber k) (hne : i ≠ p.val) :
      (O i).card ≤ 1 ∧ (i ∉ H → (I i).card + (O i).card ≤ 3) := by
    have ht : (O i).card ≤ 1 := (hh i).trans_le (hu.low _ hi hne)
    refine ⟨ht,?_⟩
    intro hiH
    by_cases heq : i = q.val
    · subst i
      have hi₂ : (I q.val).card = 2 :=
        hq (fun he => hne (congrArg Subtype.val he.symm)) hiH
      rw [hi₂]
      exact Nat.add_le_add_left ht 2
    have hz : (O i).card = 0 := (hh i).trans (card_eq_zero.mpr (hu.alone _ hi hne heq))
    rw [hz,add_zero]
    exact (he ⟨i,hi⟩).2

  have h₂ (hh' : (O p.val).card = 2) :
      p.val ∈ H ∨ Safe a b p.val (fun e => decide (e ∈ O p.val)) := by
    right
    exact port_remains (p:=p) hd hm he (hu.pair ((hh p.val).symm.trans hh'))
  have h₃ : decide (k = r) = true ∨ O p.val ≠ ∅ := by
    by_cases h : k = r
    · exact .inl (decide_eq_true h)
    exact .inr (mt hp.mpr h)
  have hx := Mandate.sites (a:=a) (b:=b) (S:=fiber k) (u:=c.val) (t:=p.val) (q:=decide (k = r)) (fun e => hl e.val) hm c.property p.property
    (mt Subtype.ext hc.1) hH (fun i hi => (he ⟨i,hi⟩).2) hsrc h₁ hv
    ((hh p.val).trans_le hu.cap) h₂ h₃
  obtain ⟨u,hu',t,ht',hs,hq',hm'⟩ := hx
  refine ⟨u,hu',t,ht',hs,hq',fun A B ho P hp' => (hm' A B ho P hp').trans ?_⟩
  have hh' : (H.card : ℝ) ≤ (C.allowance k : ℝ) + bonus := by exact_mod_cast hcard
  change 4 * ((fiber k).card : ℝ) + 2 * H.card -
    4 * ((if O p.val = ∅ then {p.val} else (∅ : Finset (Fin n))).card : ℝ) ≤ limit r k + 2 * bonus
  by_cases h : k = r
  · rw [limit,ite_eq_left h,ite_eq_left (hp.mp h),card_singleton,Nat.cast_one]
    unfold base
    linarith only [hh']
  rw [limit,ite_eq_right h,ite_eq_right (mt hp.mpr h),card_empty,Nat.cast_zero]
  unfold base
  linarith only [hh']

set_option maxHeartbeats 500000 in
theorem canTrimWith_of_order (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hy : Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2)
    (hn : 3 ≤ (fiber k).card) (hu : ExitShape X r k p q) (hc : RedCandidate X k p q c)
    (bonus : ℕ) (H : Finset (Fin n)) (hH : H ⊆ fiber k) (hcard : H.card ≤ C.allowance k + bonus)
    (hc₁ : c.val ∉ H → (neigh (subGraph d C k s) c).card = 2)
    (hq : p ≠ q → q.val ∉ H → (neigh (subGraph d C k s) q).card = 2) :
    canTrimWith (job d C r) w (name d C k) (localDrop (job d C r) w (name d C k) s) bonus = true := by
  let D := localDrop (job d C r) w (name d C k) s
  have hd (e : X.Wire) (he : ¬ ((encoding h hw).idx e).val ∉ D) :
      X.a e ∈ fiber k ∧ X.b e ∈ fiber k := by
    obtain ⟨ha,hb⟩ := localDrop_inside h hw (not_not.mp he)
    exact ⟨mem_fiber.mpr ha,mem_fiber.mpr hb⟩
  have hm := sub_member h hw r k s hy hn
  have he := sub_exit h hw r k s hy hn
  have hh := same_ports h hw r k s
  apply (canTrimWith_iff h).mpr
  apply (liveTape h hw D).comparison (liveFits h hw ho k D) hm
  exact kept_target_with (B:=fun e => ((encoding h hw).idx e).val ∉ D) hu hc bonus H hH hcard hd hm he hh
    (fun ht => (sub_inner h hw r k s c).trans (hc₁ ht))
    (fun hp ht => (sub_inner h hw r k s q).trans (hq hp ht))


end Poly.Layout.Physical.Remote
