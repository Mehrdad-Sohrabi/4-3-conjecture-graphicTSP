import Poly.DualRunPhysical
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}
open Gap.Source Gap.Slots Gap.Links Gap.Circle.Stem
open Gap.Labelled
variable {p q c : ↥(fiber k)} {s : Trio}

set_option maxHeartbeats 800000 in
theorem canDual_of_order_with (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hl : X.LinkedExits k) (hu : ExitShape X r k p q) (hc : RedCandidate X k p q c)
    (hq : (Missing.ports X.a X.b (fiber k) q.val).card = 1) (hk : k ≠ r)
    (hr : Region (subGraph d C k s) p q) {z : ℕ}
    (hz : (neigh (subGraph d C k s) c).card = 2 ∨ 1 ≤ C.allowance k + z) :
    canDualWith (job d C r) w (name d C k) (localDrop (job d C r) w (name d C k) s) z = true := by
  let D := localDrop (job d C r) w (name d C k) s
  let a (e : Kept h hw D) := X.a e.val
  let b (e : Kept h hw D) := X.b e.val
  let I := Missing.inner a b (fiber k)
  let O := Missing.ports a b (fiber k)
  have hh := same_ports h hw r k s
  obtain ⟨hp,hq'⟩ := shape_pins hu hq hk
  have hb := dual_bypass h hw r hl hr hp hq'
  have hactive : Safe a b c.val (fun e => decide (e ∈ I c.val)) := by
    have ht := hr.cuts {c} (singleton_nonempty _) (by simp [hc.1.symm]) (by simp [hc.2.1.symm])
    rw [Shore.singleton] at ht
    have hf := live_effective h hw r k s c (fun e => decide (e ∈ Missing.inner X.a X.b (fiber k) c.val))
      hb (fun _ he _ h' => by simp [he,h']) (card_pos.mp (lt_of_lt_of_le (by decide) ht)) hc.2.2
    convert hf using 1
    funext i
    simp [I,Missing.inner,Labelled.inc,a,b]
  have hpair (hx : (O p.val).card = 2) : Safe a b p.val (fun e => decide (e ∈ O p.val)) := by
    obtain ⟨u,_,hpu⟩ := hr.left
    have hf := live_effective h hw r k s p (fun e => decide (e ∈ Missing.ports X.a X.b (fiber k) p.val))
      hb (by
        intro e he f hf
        simp [Missing.ports,mem_fiber.mp (mem_filter.mp he).2.2,mem_fiber.mp (mem_filter.mp hf).2.2])
      ⟨u,mem_neigh.mpr hpu⟩ (hu.pair ((hh _).symm.trans hx))
    convert hf using 1
    funext i
    simp [O,Missing.ports,a,b]
  have hp' : O p.val ≠ ∅ := by
    rw [ne_eq,←card_eq_zero,hh,card_eq_zero]
    exact mt hu.endOk.mpr hk
  have he (x : ↥(fiber k)) (hx : Inner p q x) : O x.val = ∅ := by
    rw [←card_eq_zero,hh,card_eq_zero]
    exact hu.alone _ x.property (Subtype.val_injective.ne hx.1) (Subtype.val_injective.ne hx.2)
  have hc' : (neigh (subGraph d C k s) c).card ≤ 2 + (allowance d (name d C k) + z) := by
    rw [allowance_eq h]
    have ht : (neigh (subGraph d C k s) c).card ≤ 3 := hr.cubic _
    omega
  obtain ⟨hj,hn⟩ := live_endpoints h hw r k s
  have hf := Mandate.Two.eligible (liveTape h hw D) (liveFits h hw ho k D) hr
    (c:=c) ⟨hc.1,hc.2.1⟩ hj (sub_inner h hw r k s) hn hb hactive ((hh _).trans_le hu.cap)
    hp' hpair ((hh _).trans hq) he hc'
  rw [canDualWith,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  exact ⟨(name_inj h).ne hk,List.ne_nil_of_mem hf⟩

theorem canDual_of_order (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hl : X.LinkedExits k) (hu : ExitShape X r k p q) (hc : RedCandidate X k p q c)
    (hq : (Missing.ports X.a X.b (fiber k) q.val).card = 1) (hk : k ≠ r)
    (hr : Region (subGraph d C k s) p q)
    (hz : (neigh (subGraph d C k s) c).card = 2 ∨ 1 ≤ C.allowance k) :
    canDual (job d C r) w (name d C k) (localDrop (job d C r) w (name d C k) s) = true :=
  canDual_of_order_with h hw ho hl hu hc hq hk hr (z:=0) hz

end Poly.Layout.Physical.Remote
