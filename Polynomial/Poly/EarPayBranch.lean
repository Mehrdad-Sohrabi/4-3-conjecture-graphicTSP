import Poly.EarPayHybrid
import Poly.PivotRunGlobal

/-! # A tagged ordinary branch has to be a pivot -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section

open Gap.Cover

theorem branch_entry (hk : C.Ordinary k) (hg : X.GoodAt k) : 
    Price X k false (base k) ∨ (∀ v, Physical.charge X v k ≤ 2) ∨ Nonempty (X.Pivot k) := by
  have ht' := hg.nonring
  obtain ⟨hd,hl,hu,_⟩ := hg
  by_cases hc : (X.outs k).card = 2
  case neg =>
    have he : (X.outs k).card = 1 := by omega
    refine .inr (.inl fun v => ?_)
    unfold Physical.charge
    split <;> omega
  have ht := (ht' hc (not_plain hk) (no_ring_ordinary hk)).resolve_right (fun h => h.1 hk)
  rcases X.together_or_separate k hu with hs|⟨v,hv,hh⟩
  · obtain ⟨e,d,hne,heq⟩ := card_eq_two.mp hc
    have hn : X.a e ≠ X.a d := fun h => hne (hs (by rw [heq];simp) (by rw [heq];simp) h)
    by_cases ha : ∃ v ∈ fiber k, v ≠ X.a e ∧ v ≠ X.a d ∧ X.Active k v
    · obtain ⟨v,hv,h₁,h₂,ha⟩ := ha
      have hf : X.Free k := by
        refine ⟨v,hv,?_,X.one hk v hv,ha⟩
        simp [heq,h₁,h₂]
      refine .inl (.inl ⟨not_plain hk,free_at (not_plain hk) hu hs hf
        (e:=e) (by simp [heq]) ?_⟩)
      intro i hi _
      exact (X.one hk _ (mem_filter.mp hi).2.1).le
    push Not at ha
    exact .inr (.inr ⟨⟨e,d,heq,hn,ht,X.one hk,ha⟩⟩)
  refine .inr (.inl fun _ => ?_)
  simp [Physical.charge,hc,hold_same hd hv hh ht]


open Poly.Layout.Physical Poly.Layout.Dispatch
theorem branch_pivot {d : Record} {w : Solution} {r : C.Piece}
    (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hne : k ≠ r) (hl : Leaves d C w r k) (hk : C.Ordinary k) (ht : X.Admissible k) :
    Nonempty (X.Pivot k) := by
  obtain ⟨hp,hc⟩ := passed_over h hw (down hm.1 hm.2.1) hne hl
  rcases ht with ⟨hg,_⟩|ht
  · rcases branch_entry hk hg with h'|h'|h'
    · exact (hp (round_bill h' (not_plain hk) (by linarith))).elim
    · obtain ⟨v,hv⟩ := Contraction.onto C.packing r
      have hh := hc v hv (Installed.closed_circle X hk)
      have hv' := h' v
      omega
    exact h'
  exact (no_ring_ordinary hk ht.2.1).elim

end
end Poly.Layout.Mandate
