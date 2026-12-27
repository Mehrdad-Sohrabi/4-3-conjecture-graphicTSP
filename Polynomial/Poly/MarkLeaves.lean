import Poly.MarkBalance
import Poly.SortedExact

/-! # Classifying the members actually sent to the terminal procedure -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section

open Poly.Layout.Physical Poly.Layout.Dispatch Gap.Cover
variable {d : Record} {w : Solution} {r : C.Piece}

theorem round_bill (hp : Price X k false c) (hn : ¬Contraction.Plain k)
    (hc : c ≤ base k + 1) : Price X k false (base k + 2 * C.allowance k) := by
  rcases hp with ⟨_,u,hu,t,ht,hne,hq,hm⟩|⟨v,hv,_⟩
  · refine .inl ⟨hn,u,hu,t,ht,hne,hq,?_⟩
    intro A B h P hp
    have h' : 2 * (bill (fiber k) A P : ℝ) ≤ 4 * ((fiber k).card : ℝ) + 1 :=
      (hm A B h P hp).trans hc
    have hnat : 2 * bill (fiber k) A P ≤ 4 * (fiber k).card + 1 := by exact_mod_cast h'
    have hh : 2 * bill (fiber k) A P ≤ 4 * (fiber k).card := by omega
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2 * (C.allowance k : ℝ)))
    unfold base
    exact_mod_cast hh
  have h₃ := three k hn
  rw [hv,card_singleton] at h₃
  omega

theorem passed_over (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hne : k ≠ r) (ht : name d C k ∈ Poly.Layout.Physical.terminals (job d C r) w) :
    ¬ Price X k false (base k + 2 * C.allowance k) ∧
      ∀ v : Fin n, C.owner v = r → C.circlePart k →
        2 + C.allowance k < Poly.Layout.Physical.charge X v k := by
  obtain ⟨hd,hs⟩ := (terminal_iff h hw (ho k)).mp ht
  constructor
  · simpa [hne,limit] using skipped h hw ho hd
  intro v hv hc
  simpa [demand_eq hv,hne] using hs hc

theorem ordinary_terminal (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hne : k ≠ r) (ht : name d C k ∈ Poly.Layout.Physical.terminals (job d C r) w)
    (hk : C.Ordinary k) (hm : Menu X k (rate X k)) :
    Terminal X k (rate X k) ∨ Nonempty (X.Pivot k) ∧ base k ≤ rate X k := by
  obtain ⟨hp,hc⟩ := passed_over h hw ho hne ht
  rcases hm with hp'|⟨_,hu⟩|ht
  · apply False.elim
    exact hp (round_bill hp' (not_plain hk) (by unfold rate; split_ifs <;> linarith))
  · obtain ⟨v,hv⟩ := Contraction.onto C.packing r
    have hh := hc v hv (Installed.closed_circle X hk)
    have hh' := hu v
    omega
  exact ht

theorem nonordinary_terminal (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (ha : X.ForestActive) (hl : X.LinkedExits k) (hg : TwoConnected M)
    (hne : k ≠ r) (ht : name d C k ∈ Poly.Layout.Physical.terminals (job d C r) w)
    (hk : ¬ C.Ordinary k) (hh : X.Admissible k) :
    (Short X k ∧ Critical C k) ∨
    (C.circlePart k ∧ C.RingMember k ∧ ShortCircuit X k ∧
      C.fixedSites k = (X.outs k).image X.a ∧ (C.fixedSites k).card = 2) := by
  obtain ⟨hp,hc⟩ := passed_over h hw ho hne ht
  by_cases hx : C.circlePart k
  · right
    obtain ⟨v,hv⟩ := Contraction.onto C.packing r
    rcases circle_alternative (v:=v) ha hl hh hx with hp'|h₁|⟨hs,hsub,h₂⟩
    · exact (hp hp').elim
    · exact ((hc v hv hx).not_ge h₁).elim
    have hr : C.RingMember k := by
      by_contra hn
      have hp' : ¬Contraction.Plain k :=
        ((declining h).mp ((terminal_iff h hw (ho k)).mp ht).1).1
      have hcl := C.cycle_piece hp' hn
      have ha' := C.paid_allowance (A:=k) (fun hd => hk ⟨hcl,hd,C.ordinary _ hcl hd⟩)
      have := hs.1
      omega
    have h₃ := ring_fixed hr hx hs.1
    exact ⟨hx,hr,hs,eq_of_subset_of_card_le hsub ((round_count hh).trans h₃),by omega⟩
  have hh' : Short X k := by_contra fun hn => hp (classified hg hl hh hn)
  exact .inl ⟨hh',short_critical ha hx hh'⟩

theorem root_terminal (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (ha : X.ForestActive) (hr : X.outs r = ∅)
    (ht : name d C r ∈ Poly.Layout.Physical.terminals (job d C r) w) :
    ShortSource X r ∧ Critical C r ∧ C.fixedSites r = ∅ := by
  obtain ⟨hd,hs⟩ := (terminal_iff h hw (ho r)).mp ht
  have hn : ¬C.circlePart r := fun hc => by
    have hh := hs hc
    simp [Poly.Layout.Physical.demand,hr] at hh
    omega
  have hh : ShortSource X r := by
    by_contra hh
    apply skipped h hw ho hd
    simpa [limit,add_sub_right_comm] using classified_root hr hh
  refine ⟨hh,short_critical ha hn (.inl hh),?_⟩
  have hsub : C.fixedSites r ⊆ (X.outs r).image X.a :=
    by_contra fun h => hh.2.2 (forest_free ha h)
  simpa [hr] using hsub

end
end Poly.Layout.Mandate
