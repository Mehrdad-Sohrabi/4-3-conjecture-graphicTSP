import Poly.SectorBase
import Poly.OrderDraft
import Poly.QuietSheetSpec
import Gap.AccountsAppend
import Poly.ScopeKept

namespace Poly.Layout.Mandate
open Finset Gap Gap.Assembly Gap.Accounts Gap.Labelled Gap.Missing Gap.Circle.Stem Poly.Outer.Direct
open scoped Classical

variable {n : ℕ} {E I : Type} [Fintype E] [DecidableEq E] [Fintype I]
    {G : SimpleGraph (Fin n)} {a b A B : E → Fin n} {f rank : Fin n → ℕ}
    {S R U Z : Finset (Fin n)} {P : Fin n → Finset E} {C : I → E → Bool}
    {p : I → ℝ} {D F : I → Piece (Fin n)} {c d : ℝ}


variable (h : Oriented G a b A B S R f rank P p C)
include h

theorem Oriented.charge {v : Fin n} (hv : v ∈ S) (he : exits A v ≠ ∅) :
    2 ≤ units (exits A v) (P v) := by
  have hp := card_pos.mpr (ne_empty_iff_nonempty.mp he)
  by_cases hn : (P v).Nonempty
  · obtain ⟨hc,hs,_⟩ := (h.best v hv).sound hn
    exact (hc.symm.trans_le (card_le_card hs)).trans (Nat.le_add_right _ _)
  simp only [units,he,hn,or_self,ite_false]
  omega

theorem Oriented.peak {v : Fin n} (hv : v ∈ S) (he : exits A v ≠ ∅)
    (heven : ∀ i, Even ((exits A v).filter fun e => C i e).card) :
    3 ≤ units (exits A v) (P v) := by
  have ht := card_pos.mpr (ne_empty_iff_nonempty.mp he)
  obtain ⟨e,he'⟩ := ne_empty_iff_nonempty.mp he
  have ha : A e = v := (mem_filter.mp he').2
  have hm := h.law.marginal e (ha.symm ▸ hv)
  by_cases hn : (P v).Nonempty
  · obtain ⟨hc,hs,_⟩ := (h.best v hv).sound hn
    have hh := card_le_card hs
    by_contra! hh'
    have hh'' : (exits A v).card ≤ 2 := by unfold units at hh'; omega
    have all (i : I) : C i e = true := by
      obtain ⟨d,hd,hc'⟩ := h.use.1 i v hv hc
      have hu := card_pos.mpr (show ((exits A v).filter fun d => C i d).Nonempty from
        ⟨d,mem_filter.mpr ⟨hs hd,hc'⟩⟩)
      obtain ⟨m,hm⟩ := heven i
      have heq := eq_of_subset_of_card_le (filter_subset (fun d => C i d = true) (exits A v))
        (by omega)
      have hmem : e ∈ (exits A v).filter fun d => C i d := by rw [heq];exact he'
      exact (mem_filter.mp hmem).2
    simp only [all,ite_true,h.law.prob] at hm
    norm_num at hm
  simp only [units,he,hn,or_self,ite_false]
  by_contra! hh
  have hs : exits A v = {e} := eq_singleton_iff_unique_mem.mpr
    ⟨he',fun d hd => card_le_one.mp (show (exits A v).card ≤ 1 by omega) d hd e he'⟩
  have no (i : I) : C i e = false := by
    specialize heven i
    cases hx : C i e
    · rfl
    have ht' : ((exits A v).filter fun d => C i d) = {e} := by
      ext j
      simp only [mem_filter,hs,mem_singleton]
      exact ⟨And.left,fun h' => ⟨h',h'.symm ▸ hx⟩⟩
    rw [ht',card_singleton] at heven
    norm_num at heven
  simp only [no,Bool.false_eq_true,ite_false,sum_const_zero] at hm
  norm_num at hm

end Poly.Layout.Mandate
