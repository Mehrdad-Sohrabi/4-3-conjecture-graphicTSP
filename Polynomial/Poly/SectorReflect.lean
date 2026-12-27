import Poly.Sector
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


variable {r : E → Bool}

def difference (Z : Finset (Fin n)) (m : Piece ↥Z) (L : Piece (Fin n)) : Piece (Fin n) :=
  fun u v => if u ∈ Z ∧ v ∈ Z then Blocks.extend m u v + L u v else 0

theorem append_reflect (hl : ∀ e, A e ≠ B e) (hZ : Z ⊆ S) (m : Piece ↥Z)
    (x : E → Bool) (u v : Fin n) :
    Even (Accounts.append A B Z r x m u v + charged A B Z x u v +
      difference Z m (charged A B S x) u v) := by
  let y (e : E) := if B e ∈ Z then false else x e
  have hr : Reflects A B Z y (matrix A B (outCount A B Z r x)) := by
    refine matrix_reflects hl ?_
    intro e
    by_cases ha : A e ∈ Z <;> by_cases hb : B e ∈ Z <;> cases he : x e <;> cases h : r e <;>
      simp [outCount,outgoing,y,ha,hb,he,h,copies]
  specialize hr u v
  unfold Accounts.append difference
  by_cases h : u ∈ Z ∧ v ∈ Z
  · have he : charged A B Z y u v = 0 := by
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
      intro e
      simp only [mem_filter,y]
      split_ifs <;> grind
    have hc : charged A B Z x u v = charged A B S x u v := by
      unfold charged
      apply congrArg Finset.card
      ext e
      simp only [mem_filter]
      have := hZ h.1
      have := hZ h.2
      grind
    rw [he,add_zero] at hr
    rw [hc,ite_eq_left h]
    rw [show ∀ a b c : ℕ, a + b + c + (a + c) = b + ((a + c) + (a + c)) by intros;omega]
    exact hr.add ⟨_,rfl⟩

  have he : charged A B Z y u v = charged A B Z x u v := by
    unfold charged
    apply congrArg Finset.card
    ext e
    simp only [mem_filter,y]
    split_ifs <;> grind
  have hx : Blocks.extend m u v = 0 := by
    by_cases hu : u ∈ Z <;> by_cases hv : v ∈ Z <;> simp_all [Blocks.extend]
  rw [hx,zero_add,ite_eq_right h,add_zero,← he]
  exact hr

end Poly.Layout.Mandate
