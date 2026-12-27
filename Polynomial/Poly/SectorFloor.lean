import Poly.SectorCharge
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

theorem Oriented.floor (hs : Z ⊆ S) :
    2 * Z.card ≤ bill Z A P + 2 * (Z ∩ R).card := by
  have hv (v) (hv : v ∈ Z) :
      2 ≤ units (exits A v) (P v) + if v ∈ R then 2 else 0 := by
    by_cases hr : v ∈ R
    · simp [hr]
    simpa only [hr,ite_false,add_zero] using h.charge (hs hv) (h.outlet _ (hs hv) hr)
  have he := sum_le_sum hv
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const] at he
  simpa only [smul_eq_mul,mul_comm,bill] using he

theorem Oriented.above (hs : Z ⊆ S) (hv : ∃ v ∈ Z, 3 ≤ units (exits A v) (P v)) :
    2 * Z.card + 1 ≤ bill Z A P + 2 * (Z ∩ R).card := by
  obtain ⟨v,hv,ht⟩ := hv
  have he := h.floor (Z:=Z.erase v) ((erase_subset v Z).trans hs)
  have hx : (Z.erase v ∩ R).card ≤ (Z ∩ R).card := card_le_card
    (fun i hi => mem_inter.mpr ⟨erase_subset v Z (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩)
  have hh : bill (Z.erase v) A P + units (exits A v) (P v) = bill Z A P :=
    sum_erase_add _ _ hv
  rw [card_erase_of_mem hv] at he
  have := card_pos.mpr (show Z.Nonempty from ⟨_,hv⟩)
  omega

end Poly.Layout.Mandate
