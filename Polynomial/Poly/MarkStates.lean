import Poly.MarkMenu

/-! # Realizing the terminal prices under all internal gate requests -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section

open Gap.Assembly
variable {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}

def StatePrice (X : Wiring C.packing M) (k : C.Piece) (p : I → ℝ)
    (B : I → X.Wire → Bool) (c : ℝ) :=
  ∃ m : I → Piece ↥(fiber k), (∀ i, X.InternalState k (B i) (m i)) ∧
    (∑ i, p i * (3 * Gap.length (m i))) ≤ c

theorem two_states (ht : TwoSite X k c)
    (hw : SiteLaw X.a X.b (fiber k) p B)
    (he : Equipped (X.requestAt k) (fiber k) p B) :
    StatePrice X k p B (c - exitFee X k) := by
  obtain ⟨W,a,b,t,hne,hp,hn,⟨o,hopen,hval⟩,hc⟩ := ht
  obtain ⟨z,hz,hz'⟩ := W.closed_state
  let u := W.atPos a
  let w := W.atPos b
  let g (i : I) := X.mark W (B i) a
  have hm : (∑ i, if g i then p i else 0) = 2 / 3 :=
    X.mark_law W he ((X.active_mem W a).mpr hp)
  let f (i : I) := state z o (g i)
  refine ⟨f,fun i => ?_,?_⟩
  · have hw' : u ≠ w := W.atPos.injective.ne hne
    have hq := parity_two (fun e => (X.physical e).ne) (hw.even i) (Subtype.val_injective.ne hw') hn
    have hmark (v : ↥(fiber k)) :
        Odd (Gap.Accounts.marks X.a X.b (fiber k) (B i) v.val) ↔ g i = true ∧ (v = u ∨ v = w) := by
      rw [hq]
      simp only [Subtype.val_inj]
      rfl
    obtain ⟨hs,hk,hv,hconn⟩ := gate_state hz hopen (g i)
      (fun v => Gap.Accounts.marks X.a X.b (fiber k) (B i) v.val) hmark
    exact ⟨⟨hs,hk,hconn⟩,hv⟩
  have hh : (∑ i, p i * (3 * Gap.length (f i))) =
      (∑ i, p i) * (3 * Gap.length z) +
        (∑ i, if g i then p i else 0) * (3 * (Gap.length o - Gap.length z)) := by
    rw [sum_mul,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases h : g i <;> simp [f,state,h]; ring
  rw [hh,hw.prob,hm]
  linarith

theorem closed_states (ht : ClosedSite X k c)
    (hw : SiteLaw X.a X.b (fiber k) p B) : StatePrice X k p B (c - exitFee X k) := by
  obtain ⟨W,hzero,hh⟩ := ht
  obtain ⟨m,hm,hl⟩ := W.closed_state
  refine ⟨fun _ => m,fun i => ⟨⟨hm.symm,hm.supp,hm.conn⟩,?_⟩,?_⟩
  · intro v
    apply (hm.even v).add
    apply X.quiet (B i) (hw.even i)
    intro hv ha
    obtain ⟨a,ha,_⟩ := X.physical_site W hv ha
    rw [hzero] at ha
    contradiction
  rw [← sum_mul,hw.prob,one_mul,hl]
  linarith

def externalBound (X : Wiring C.packing M) (k : C.Piece) :=
  if X.OnlyOut k ∧ (X.outs k).card = 3 then (6 : ℝ) else exitFee X k

theorem external_le (X : Wiring C.packing M) (k : C.Piece) :
    externalBound X k ≤ exitFee X k := by
  unfold externalBound
  split
  · rename_i h
    norm_num [exitFee,h.2]
  exact le_rfl

theorem StatePrice.mono {c' : ℝ} (h : StatePrice X k p B c) (hle : c ≤ c') :
    StatePrice X k p B c' := by
  obtain ⟨m,hm,hh⟩ := h
  exact ⟨m,hm,hh.trans hle⟩

theorem terminal_states (ht : Terminal X k c)
    (hw : SiteLaw X.a X.b (fiber k) p B)
    (he : Equipped (X.requestAt k) (fiber k) p B) :
    StatePrice X k p B (c - externalBound X k) := by
  rcases ht with ht|⟨W,hs,hh⟩|ht
  · exact (two_states ht hw he).mono (sub_le_sub_left (external_le _ _) _)
  · obtain ⟨m,hm,hp⟩ := X.three_price W hs p B hw he
    refine ⟨m,hm,hp.trans ?_⟩
    rcases hh with hh|⟨ho,h₃,hb⟩
    · linarith [external_le X k]
    rw [externalBound,ite_eq_left ⟨ho,h₃⟩]
    linarith
  exact (closed_states ht hw).mono (sub_le_sub_left (external_le _ _) _)

end
end Poly.Layout.Mandate
