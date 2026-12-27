import Poly.RelayMachine
import Poly.RelayLaw
import Poly.RemoteFixRestore

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Weave.Hybrid Poly.Coupling.Stack Poly.Coupling.Stack.Bits

open Poly.Outer.Direct ArmPay

theorem ready (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hq : Outer.Requests (encoding h hw) T P) (hp : Bundle P X.a X.b) :
    ∃ Q, Outer.Bundled (encoding h hw) Q (distributeLaw (job d C r) w T) ∧
    (∀ k, name d C k ∉ targets (job d C r) w → ∀ i ∈ fiber k, Q i = P i) ∧
    (∀ k, name d C k ∈ targets (job d C r) w →
      ∃ i ∈ fiber k, Q i = X.outs k) := by
  have ho := down hm.1 hm.2.1
  obtain ⟨L,hL⟩ := orientation (S:=targets (job d C r) w) (r:=r) h hw ho
    (fun k hk => ((targets_iff h hw ho hm.1).mp hk).2.2)
  have hz := bundled ho hL hq hp
  obtain ⟨F,h₁,h₂,h₃,h₄⟩ := restored ho hL (requests ho hL hq) hz
  refine ⟨recovered L P,reconstitute hp hz (mask_length _ _ _ _) h₁ h₂ h₃ h₄,?_,?_⟩
  · intro k hk i hi
    have hn : L k = none := by
      by_contra hn
      exact hk ((hL.marked k).mpr (Option.isSome_iff_ne_none.mpr hn))
    exact rec_same hn hi
  intro k hk
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ((hL.marked k).mp hk)
  exact ⟨_,l.left,by rw [rec_changed hl l.left,ite_eq_left rfl]⟩

theorem pivot_mode (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hb : EarPay.Balanced X ({r} : Finset C.Piece)ᶜ)
    (hk : name d C k ∈ targets (job d C r) w) (hp : ∃ i ∈ fiber k, P i = X.outs k) :
    Mode d (flipList (job d C r) w) X k ∅ (invoice X r k) P := by
  have ho := down hm.1 hm.2.1
  obtain ⟨_,hc,⟨l⟩⟩ := (targets_iff h hw ho hm.1).mp hk
  have hne : k ≠ r := by
    rintro rfl
    have hh := l.size
    simp [hm.1] at hh
  have hu : name d C k ∈ flipList (job d C r) w := List.mem_append.mpr (.inr hk)
  have he : limit r k ≤ invoice X r k := by
    by_contra! hs
    have hh := (need_discount hb hs).2.2.1
    rw [l.size] at hh
    omega
  apply Loans.mode_mono _ he
  rw [Mode,ite_eq_left hu]
  obtain ⟨i,hi,hi'⟩ := hp
  refine ⟨ho k,l.two,hc.2,fun _ => false,fun _ => .inr (.inl
    ⟨i,hi,by rw [hi',l.size],by rw [hi']⟩),?_⟩
  simp [limit,hne,base,Labelled.price,l.size]
  <;> linarith [Nat.cast_nonneg (α:=ℝ) (C.allowance k)]

end Poly.Layout.Physical.Remote
