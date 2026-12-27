import Poly.SectorReflect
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


def Passage (A B : E → Fin n) (Z R : Finset (Fin n)) (f : Fin n → ℕ)
    (P : Fin n → Finset E) (C : I → E → Bool) : Prop :=
  ∃ r : E → Bool, (4 * (Z.card : ℝ) - 4) + (∑ e ∈ outgoing A B Z, price r e) ≤
    2 * (bill Z A P : ℝ) ∧
    (Disjoint Z R → ∀ i, ∃ e ∈ outgoing A B Z, (C i e = true ∨ r e = true) ∧
      ∀ v ∈ Z, f (A e) ≤ f v)

variable (h : Oriented G a b A B S R f rank P p C)
include h
theorem Oriented.rebate (hZ : Z ⊆ S) (hpass : Passage A B Z R f P C) (m : I → Piece ↥Z)
    (hsym : ∀ i u v, m i u v = m i v u)
    (hsupp : ∀ i (u v : ↥Z), ¬G.Adj u.val v.val → m i u v = 0)
    (hev : ∀ i (v : ↥Z), Even (deg (m i) v + Accounts.marks A B Z (C i) v.val))
    (hconn : ∀ i T, T.Nonempty → T ≠ univ → 0 < cut (m i) T)
    (hc : (∑ i, p i * (3 * Gap.length (m i))) ≤ 4 * (Z.card : ℝ) - 6) :
    Sector G A B S R Z f rank p C (fun i => difference Z (m i) (charged A B S (C i)))
      (2 * (bill Z A P : ℝ) - 2) := by
  obtain ⟨r,hp,hget⟩ := hpass
  refine ⟨fun i => Accounts.append A B Z r (C i) (m i),?_,?_,
    fun i => append_parity (fun e => (h.host e).ne) (hev i),?_,
    fun i => append_reflect (fun e => (h.host e).ne) hZ (m i) (C i),?_⟩
  · intro i u v
    simp only [Accounts.append]
    rw [matrix_symm]
    by_cases hu : u ∈ Z <;> by_cases hv : v ∈ Z <;> simp [Blocks.extend,hu,hv]
    exact hsym _ _ _
  · intro i u v huv
    simp only [Accounts.append]
    have he : Blocks.extend (m i) u v = 0 := by
      by_cases hu : u ∈ Z <;> by_cases hv : v ∈ Z <;> simp [Blocks.extend,hu,hv]
      exact hsupp _ ⟨_,hu⟩ ⟨_,hv⟩ huv
    rw [he,zero_add]
    apply sum_eq_zero
    intro e _
    have h₁ := h.host e
    have h₂ := h₁.symm
    split_ifs <;> grind

  · intro i T ht hr v hv hz hmin
    by_cases he : Z ⊆ T
    · obtain ⟨e,hout,her,hl⟩ := hget (Disjoint.mono_left he hr) i
      obtain ⟨_,ha,hb⟩ := mem_filter.mp hout
      refine ⟨_,he ha,_,fun hj => ?_,?_,or_iff_not_imp_left.mpr (h.down e (hZ ha))⟩
      · exact (h.lower e (hZ ha) (ht hj)).not_ge ((hl v hz).trans (hmin _ hj))
      apply lt_of_lt_of_le _ (Nat.le_add_left _ _)
      apply matrix_uses
      rw [outCount,ite_eq_left hout]
      simp only [copies]
      split_ifs <;> grind
    have ht' : (Blocks.shore Z T).Nonempty := ⟨⟨v,hz⟩,Blocks.mem_shore.mpr hv⟩
    have hn : Blocks.shore Z T ≠ univ := by
      intro hh
      apply he
      exact fun x hx => Blocks.mem_shore.mp
        (show (⟨x,hx⟩ : ↥Z) ∈ Blocks.shore Z T by simp only [hh,mem_univ])
    have hu := hconn i _ ht' hn
    by_contra! hf
    apply hu.ne'
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro j hj
    have hm := hf u.val (Blocks.mem_shore.mp hu) j.val (mt Blocks.mem_shore.mpr (mem_compl.mp hj))
    by_contra hh
    have he : 0 < Blocks.extend (m i) u.val j.val := by
      simpa [Blocks.extend] using Nat.pos_of_ne_zero hh
    exact (hm (Nat.add_pos_left he _)).1 (hZ j.property)
  rw [append_price (h.law.shrink hZ)]
  linarith only [hp,hc]

end Poly.Layout.Mandate
