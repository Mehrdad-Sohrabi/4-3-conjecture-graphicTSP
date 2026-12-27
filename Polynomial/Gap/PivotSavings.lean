import Gap.PivotForced

/-! # Charging neither ordinary cycles nor cycle-shaped ring members -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   {C : Cover G} {P : Plan C.packing G} {X : Wiring C.packing G}
   {T : Finset C.Piece} {k : C.Piece}

def cycleTax (C : Cover G) (P : Plan C.packing G) (k : C.Piece) :=
  if C.circlePart k then
    if Contraction.Noncut (Contraction.graph C.packing G) k ∨ k = P.tree.root ∨
      1 ≤ C.allowance k then 0 else 1
  else C.pivotTax P k

namespace Reached

lemma wide_rate (h : C.Reached P X T) (hg : TwoConnected G) (hne : k ≠ P.tree.root)
    (ht : k ∉ T.filter C.Ordinary) :
    X.Rate k ∅ (base k + 2 * (C.allowance k + C.cycleTax P k : ℕ)) := by
  by_cases hc : C.circlePart k
  · obtain ⟨hd,hl,hu⟩ := h.open_counts hne ht
    by_cases he : (X.outs k).card - 1 ≤ C.allowance k + C.cycleTax P k
    · exact .inl ((X.circle_open k hc hd hl).mono (by gcongr))
    have h0 : C.allowance k = 0 := by omega
    have h₂ : (X.outs k).card = 2 := by omega
    have hn : Contraction.Noncut (Contraction.graph C.packing G) k := by
      by_contra hx
      rw [cycleTax,ite_eq_left hc,ite_eq_right (by simp [hx,hne,h0])] at he
      omega
    have ht' : X.Through k := by
      by_cases hr : C.RingMember k
      · exact h.many hne hn (ring_fixed hr hc h0)
      by_cases hp : Contraction.Plain k
      · obtain ⟨v,hv⟩ := Contraction.onto C.packing k
        have hsize : fiber k ⊆ {v} := fun i hi => mem_singleton.mpr (hp i v (mem_fiber.mp hi) hv)
        have hh := card_le_card hsize
        rw [card_singleton] at hh
        have := hc.2
        omega
      have ho : C.Ordinary k := by
        have hs := C.cycle_piece hp hr
        have hh : Disjoint (fiber k) C.P := by
          by_contra hy
          have := C.paid_allowance hy
          omega
        exact ⟨hs,hh,C.ordinary _ hs hh⟩
      exact h.noncut_pair (fun h => ht (mem_filter.mpr ⟨h,ho⟩)) hne hp hr h₂ hn
    exact (X.circle_rate hc hd h₂ ht').mono (by simp; positivity)
  rw [cycleTax,ite_eq_right hc]
  exact h.pivot_rate hg hne ht

lemma wide_root (h : C.Reached P X T) (v : V) (hv : v ∈ fiber P.tree.root) :
    GateCan G X.a X.b (fiber P.tree.root) {v} X.level
      (base P.tree.root + 2 * (C.allowance P.tree.root + C.cycleTax P P.tree.root : ℕ) - 4) := by
  by_cases hc : C.circlePart P.tree.root
  · apply GateCan.mono (X.circle_root _ hc h.root v hv)
    simp; positivity
  rw [cycleTax,ite_eq_right hc,pivotTax,ite_eq_right
    (fun hh => hc (Installed.closed_circle X hh.1))]
  exact h.root_price v hv

theorem wide_tour (h : C.Reached P X T) (hg : TwoConnected G) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (C.defect + ∑ k, C.cycleTax P k : ℕ) := by
  have ha : ∑ k : C.Piece, C.allowance k = C.defect := by
    convert C.total_allowance using 2
    ext x; simp
  rw [← ha,← sum_add_distrib]
  obtain ⟨v,hv⟩ := Contraction.onto C.packing P.tree.root
  refine X.combine_rates P.tree.root h.classified.1
    (fun hm => h.kept _ (.inl rfl) (mem_filter.mp hm).1) v
    (fun k => C.allowance k + C.cycleTax P k) ?_
  intro k hk
  by_cases he : k = P.tree.root
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact .inl (h.wide_root v (mem_fiber.mpr hv))
  rw [ite_eq_right he,ite_eq_right he,sub_zero]
  exact h.wide_rate hg he hk

end Reached
end Gap.Cover
