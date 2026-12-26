import Gap.PivotSum
import Gap.EarMultiTour

/-! # Pruned forests. The ordinary surcharge is confined to cut vertices. -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   {C : Cover G} {P : Plan C.packing G} {X : Wiring C.packing G}
   {T : Finset C.Piece} {k : C.Piece}

def pivotTax (C : Cover G) (P : Plan C.packing G) (k : C.Piece) :=
  if C.Ordinary k ∧ Contraction.Noncut (Contraction.graph C.packing G) k then 0 else C.hostTax P k

lemma no_ring_ordinary (ho : C.Ordinary k) : ¬C.RingMember k := by
  obtain ⟨i,hi⟩ := Contraction.onto C.packing k
  exact hi ▸ C.cycle_avoids_ring ho.1 (mem_fiber.mpr hi)

namespace Reached

lemma pivot_rate (h : C.Reached P X T) (hg : TwoConnected G) (hne : k ≠ P.tree.root)
    (ht : k ∉ T.filter C.Ordinary) :
    X.Rate k ∅ (base k + 2 * (C.allowance k + C.pivotTax P k : ℕ)) := by
  unfold pivotTax
  split
  · rename_i hh
    obtain ⟨ho,hn⟩ := hh
    obtain ⟨hd,hl,hu⟩ := h.open_counts hne ht
    by_cases hc : (X.outs k).card = 2
    · have hm := h.noncut_pair (fun hm => ht (mem_filter.mpr ⟨hm,ho⟩)) hne (not_plain ho)
        (no_ring_ordinary ho) hc hn
      exact (X.ordinary_rate ho hd hc hm).mono (by simp)
    left
    apply GateCan.mono (X.circle_open k (Installed.closed_circle X ho) hd hl)
    gcongr
    omega
  exact .inl (h.open_price hg hne ht)

theorem pivot_tour (h : C.Reached P X T) (hg : TwoConnected G) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (C.defect + ∑ k, C.pivotTax P k : ℕ) := by
  have ha : ∑ k : C.Piece, C.allowance k = C.defect := by
    convert C.total_allowance using 2
    ext x; simp
  rw [← ha,← sum_add_distrib]
  obtain ⟨v,hv⟩ := Contraction.onto C.packing P.tree.root
  refine X.combine_rates P.tree.root h.classified.1
    (fun hm => h.kept _ (.inl rfl) (mem_filter.mp hm).1) v
    (fun k => C.allowance k + C.pivotTax P k) ?_
  intro k hk
  by_cases he : k = P.tree.root
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl]
    left
    unfold pivotTax
    split
    · rename_i hh
      apply GateCan.mono (X.root_price _ h.root _ (mem_fiber.mpr hv))
      rw [extra,ite_eq_left hh.1,Nat.cast_zero,mul_zero,add_zero,add_sub_right_comm]
      simp
    exact h.root_price v (mem_fiber.mpr hv)
  rw [ite_eq_right he,ite_eq_right he,sub_zero]
  exact h.pivot_rate hg he hk

end Reached

theorem pivot_tour (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (P : Plan C.packing G) : ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (C.defect + ∑ k, C.pivotTax P k : ℕ) := by
  obtain ⟨X,T,h⟩ := C.reach hg hn P
  exact h.pivot_tour hg

lemma pivot_noncut (hn : Contraction.Noncut (Contraction.graph C.packing G) k)
    (P : Plan C.packing G) :
    C.pivotTax P k = ringCharge (C:=C) P.tree.root k := by
  by_cases ho : C.Ordinary k
  · rw [pivotTax,ite_eq_left ⟨ho,hn⟩,ringCharge,ite_eq_right (no_ring_ordinary ho)]
  rw [pivotTax,ite_eq_right (fun h => ho h.1),hostTax,trunkTax,ite_eq_right ho,
    cutTax,ite_eq_right (fun h => h.2.2.2.2.2 hn),add_zero]

theorem noncut_tour (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (hq : TwoConnected (Contraction.graph C.packing G)) (r : C.Piece) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (C.defect + ∑ k, ringCharge (C:=C) r k : ℕ) := by
  obtain ⟨H,hr⟩ := C.augment hg hn r
  have he (k) := pivot_noncut (C:=C) (k:=k) (hq k) H.plan
  simpa only [he,hr] using C.pivot_tour hg hn H.plan

theorem noncut_ringless (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (hq : TwoConnected (Contraction.graph C.packing G)) (hr : C.Ringless) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * C.defect := by
  obtain ⟨i⟩ := (hg.connected hn).nonempty
  have hz (k : C.Piece) : ringCharge (C:=C) (C.owner i) k = 0 := ite_eq_right (C.no_ring hr k)
  simpa only [hz,sum_const_zero,add_zero] using C.noncut_tour hg hn hq (C.owner i)

end Gap.Cover
