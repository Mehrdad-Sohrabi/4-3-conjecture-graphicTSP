import Poly.RedTwinAuction

/-! # Charge and parity on a single two-edge shore -/
namespace Poly.Unlock.RedTwin
open Finset Gap Gap.Source.Patch Gap.Links Gap.Labelled Gap.Terminal
open Poly.Unlock.Patches
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {L : Ends V E} {s t : V} {f : V → ℕ}
    {A B : E → V} {R : E → Bool} {S T : Finset V} {u v : ↥S} {x y : ↥T} {j k l m : E}
    [Fintype I] {w : I → ℝ} {C : I → E → Bool} {D : I → Bool}


theorem Ledger.single_parity (h : Ledger G s t A B R I w C D) (hl : ∀ e, A e ≠ B e)
    (hs : s ∉ S) (ht : t ∉ S) (h₁ : Gate A B S u v j k) (i : I) (z : V) :
    Odd (Gap.deg (Patches.outside S ∅ (matrix A B (copies R (C i)))) z + charge u v (C i j) z) ↔
      D i = true ∧ (z = s ∨ z = t) := by
  have hev (v : V) (hv : v ∈ S) : Even (Gap.deg (matrix A B (copies R (C i))) v) := by
    rw [← Nat.not_odd_iff_even,h.odd]
    simp [ne_of_mem_of_not_mem hv hs,ne_of_mem_of_not_mem hv ht]
  by_cases hz : z ∈ S
  · have hr := h₁.deg (disjoint_empty_right S) R (C i) hl hev hz
    simp only [charge,ne_of_mem_of_not_mem hz hs,ne_of_mem_of_not_mem hz ht,
      or_self,and_false,iff_false]
    simp only [← hr,Nat.odd_iff]
    split_ifs <;> omega
  rw [read_both,eraseBoth,external _ hl (notMem_empty z),external _ hl hz]
  simp only [charge,ne_of_mem_of_not_mem u.property hz |>.symm,
    ne_of_mem_of_not_mem v.property hz |>.symm,or_self,and_false,ite_false,add_zero]
  exact h.odd i z

theorem Rotor.single_budget (h : Rotor G L s t f A B R)
    (hs : s ∉ S) (ht : t ∉ S) (h₁ : Gate A B S u v j k) :
    (∑ e, if (A e ∈ S ∧ B e ∈ S) ∨ (A e ∈ (∅ : Finset V) ∧ B e ∈ (∅ : Finset V))
      then 0 else price R e) ≤ 4 * ((Fintype.card V : ℝ) - S.card) + 2 := by
  have hh (e) : (if A e ∈ S ∧ B e ∈ S then 0 else price R e) =
      (if A e ∈ S then 0 else price R e) + (if e = j then price R j else 0) := by
    have ha := h₁.out
    have hb := h₁.away
    have hu := h₁.unique (e:=e)
    split_ifs <;> grind
  simp only [notMem_empty,false_and,or_false,hh,sum_add_distrib,h.remainder hs ht,
    sum_ite_eq',mem_univ,ite_true]
  have hx : price R j ≤ 4 := by unfold price;split <;> norm_num
  linarith only [hx]

end Poly.Unlock.RedTwin
