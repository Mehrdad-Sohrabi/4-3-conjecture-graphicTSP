import Poly.RedTwinLaw
import Poly.RedTwinCut

/-! # Cost and parity of the common exterior of two disjoint shores -/
namespace Poly.Unlock.RedTwin
open Finset Gap Gap.Source.Patch Gap.Links Gap.Labelled Gap.Terminal
open Poly.Unlock.Patches
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {L : Ends V E} {s t : V} {f : V → ℕ}
    {A B : E → V} {R : E → Bool} {S T : Finset V} {u v : ↥S} {x y : ↥T} {j k l m : E}
    [Fintype I] {w : I → ℝ} {C : I → E → Bool} {D : I → Bool}

def eraseBoth (A B : E → V) (S T : Finset V) (M : E → ℕ) :=
  Source.Patch.strip A B T (Source.Patch.strip A B S M)

lemma read_both (A B : E → V) (S T : Finset V) (M : E → ℕ) :
    Patches.outside S T (matrix A B M) = matrix A B (eraseBoth A B S T M) := by
  funext i j
  unfold Patches.outside
  rw [show (if (i ∈ S ∧ j ∈ S) ∨ (i ∈ T ∧ j ∈ T) then 0 else matrix A B M i j) =
       ∑ e, if (i ∈ S ∧ j ∈ S) ∨ (i ∈ T ∧ j ∈ T) then 0 else
        ((if j = B e then if i = A e then M e else 0 else 0) +
         (if j = A e then if i = B e then M e else 0 else 0)) by
    split <;> simp_all [matrix]]
  apply sum_congr rfl
  intro e _
  unfold eraseBoth Source.Patch.strip
  split_ifs <;> grind

lemma Gate.deg (h : Gate A B S u v j k) (hd : Disjoint S T) (R C : E → Bool)
    (hl : ∀ e, A e ≠ B e) (he : ∀ i ∈ S, Even (Gap.deg (matrix A B (copies R C)) i))
    {z : V} (hz : z ∈ S) :
    Odd (Gap.deg (Patches.outside S T (matrix A B (copies R C))) z) ↔
      C j = true ∧ (z = u.val ∨ z = v.val) := by
  rw [read_both,eraseBoth,external _ hl (disjoint_left.mp hd hz)]
  have hh := h.loads R C hl he ⟨z,hz⟩
  simpa only [Subtype.ext_iff] using hh

theorem Ledger.parity (h : Ledger G s t A B R I w C D) (hl : ∀ e, A e ≠ B e)
    (hd : Disjoint S T) (hs : s ∉ S) (ht : t ∉ S) (hs' : s ∉ T) (ht' : t ∉ T)
    (h₁ : Gate A B S u v j k) (h₂ : Gate A B T x y l m) (i : I) (z : V) :
    Odd (Gap.deg (Patches.outside S T (matrix A B (copies R (C i)))) z +
      charge u v (C i j) z + charge x y (C i l) z) ↔ D i = true ∧ (z = s ∨ z = t) := by
  have hev (Z : Finset V) (h₁ : s ∉ Z) (h₂ : t ∉ Z) (v : V) (hv : v ∈ Z) :
      Even (Gap.deg (matrix A B (copies R (C i))) v) := by
    rw [← Nat.not_odd_iff_even,h.odd]
    simp [ne_of_mem_of_not_mem hv h₁,ne_of_mem_of_not_mem hv h₂]
  by_cases hz : z ∈ S
  · have hz' : z ∉ T := disjoint_left.mp hd hz
    have hr := h₁.deg hd R (C i) hl (hev S hs ht) hz
    simp only [charge,ne_of_mem_of_not_mem x.property hz' |>.symm,
      ne_of_mem_of_not_mem y.property hz' |>.symm,ne_of_mem_of_not_mem hz hs,
      ne_of_mem_of_not_mem hz ht,or_self,and_false,ite_false,add_zero,iff_false]
    simp only [← hr,Nat.odd_iff]
    split_ifs <;> omega
  by_cases hz' : z ∈ T
  · have hr := h₂.deg hd.symm R (C i) hl (hev T hs' ht') hz'
    have hw : ∀ M, Patches.outside T S M = Patches.outside S T M := by
      intro M;funext a b;unfold Patches.outside;exact if_congr or_comm rfl rfl
    rw [hw] at hr
    simp only [charge,ne_of_mem_of_not_mem u.property hz |>.symm,
      ne_of_mem_of_not_mem v.property hz |>.symm,ne_of_mem_of_not_mem hz' hs',
      ne_of_mem_of_not_mem hz' ht',or_self,and_false,ite_false,add_zero,iff_false]
    simp only [← hr,Nat.odd_iff]
    split_ifs <;> omega
  rw [read_both,eraseBoth,external _ hl hz',external _ hl hz]
  simp only [charge,ne_of_mem_of_not_mem u.property hz |>.symm,
    ne_of_mem_of_not_mem v.property hz |>.symm,ne_of_mem_of_not_mem x.property hz' |>.symm,
    ne_of_mem_of_not_mem y.property hz' |>.symm,or_self,and_false,ite_false,add_zero]
  exact h.odd i z

end Poly.Unlock.RedTwin

namespace Poly.Unlock.RedTwin
open Finset Gap Gap.Source.Patch Gap.Links Gap.Labelled Gap.Terminal
open Poly.Unlock.Patches
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {L : Ends V E} {s t : V} {f : V → ℕ}
    {A B : E → V} {R : E → Bool} {S T : Finset V} {u v : ↥S} {x y : ↥T} {j k l m : E}
    [Fintype I] {w : I → ℝ} {C : I → E → Bool} {D : I → Bool}

theorem Ledger.mean (h : Ledger G s t A B R I w C D) (S T : Finset V) :
    (∑ i, w i * (3 * Gap.length (Patches.outside S T (matrix A B (copies R (C i)))))) =
    ∑ e, if (A e ∈ S ∧ B e ∈ S) ∨ (A e ∈ T ∧ B e ∈ T) then 0 else price R e := by
  simp only [read_both,matrix_length,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases hs : A e ∈ S ∧ B e ∈ S
  · simp [eraseBoth,Source.Patch.strip,hs]
  by_cases ht : A e ∈ T ∧ B e ∈ T
  · simp [eraseBoth,Source.Patch.strip,ht]
  simp only [eraseBoth,Source.Patch.strip,ite_eq_right hs,ite_eq_right ht,ite_eq_right (not_or.mpr ⟨hs,ht⟩)]
  exact mean_price w C h.unit h.single R e

end Poly.Unlock.RedTwin
