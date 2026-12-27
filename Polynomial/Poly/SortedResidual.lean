import Poly.SortedPolicy
import Poly.MarkRound
import Poly.MarkOutput

/-! # What can remain after both direct procedures -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

open Gap.Ear.Wiring

def Normal (X : Wiring C.packing G) (r : C.Piece) :=
  X.outs r = ∅ ∧ (∀ i, i ≠ r → X.Outlet i) ∧ X.ForestActive ∧ (∀ k, X.LinkedExits k) ∧
    ∀ k, k ≠ r → ¬ C.Ordinary k → X.Admissible k

theorem Normal.plain_prices (hm : Normal X r) (hg : TwoConnected G) : PlainPrices X r := by
  intro k hk
  by_cases he : k = r
  · subst k
    simpa [limit,add_sub_right_comm] using Mandate.root_price hm.1 (.inl hk)
  obtain ⟨v,hv,_⟩ := Mandate.singleton_vertex (X:=X) hk
  have hn : ¬C.Ordinary k := fun h => by
    have := C.ordinary_size h
    rw [hv,card_singleton] at this
    omega
  rcases hm.2.2.2.2 k he hn with ⟨ha,_⟩|⟨_,_,e,d,f,ho,_,_,hn',_⟩
  · simpa [limit,he] using Mandate.good_price hg ha (.inl hk)
  have h₁ := (mem_filter.mp (show e ∈ X.outs k by simp [ho])).2.1
  have h₂ := (mem_filter.mp (show f ∈ X.outs k by simp [ho])).2.1
  simp [hv] at h₁ h₂
  exact (hn' (h₁.trans h₂.symm)).elim

def Difficult (X : Wiring C.packing G) (r k : C.Piece) : Prop :=
  Mandate.Critical C k ∨ (k ≠ r ∧ (C.Ordinary k ∨
    (C.circlePart k ∧ Mandate.ShortCircuit X k ∧ C.fixedSites k ⊆ (X.outs k).image X.a ∧
      (C.fixedSites k).card ≤ 2)))

theorem Normal.difficult (hm : Normal X r) (hg : TwoConnected G)
    (h : Recorded d C) (hw : Written d C X w) (ht : Leaves d C w r k) :
    Difficult X r k := by
  obtain ⟨h0,ho,ha,hl,hh⟩ := hm
  have hd := down h0 ho
  obtain ⟨hf,hc⟩ := (terminal_iff h hw (hd k)).mp ht
  have hs := skipped h hw hd hf
  by_cases hd' : Mandate.Critical C k
  · exact .inl hd'
  right
  by_cases he : k = r
  · subst k
    exfalso
    by_cases hu : C.circlePart r
    · have := hc hu
      simp [demand,h0] at this
      omega
    apply hs
    simpa [limit,add_sub_right_comm] using Mandate.regular_root ha h0 hu hd'
  refine ⟨he,?_⟩
  by_cases hu : C.Ordinary k
  · exact .inl hu
  have hp := hh k he hu
  have hnot : ¬ Mandate.Price X k false (base k + 2 * C.allowance k) := by simpa [limit,he] using hs
  by_cases hb : C.circlePart k
  · obtain ⟨v,hv⟩ := Contraction.onto C.packing r
    rcases (Mandate.circle_alternative (v:=v) ha (hl k) hp hb).resolve_left hnot with hm|hm
    · have hh' := hc hb
      rw [demand_eq (v:=v) (show C.owner v = r from hv),ite_eq_right he,add_zero] at hh'
      exact (not_lt_of_ge hm hh').elim
    exact .inr ⟨hb,hm⟩
  exact (hnot (Mandate.regular_price hg ha (hl k) hp hb hd')).elim

end Poly.Layout.Physical
