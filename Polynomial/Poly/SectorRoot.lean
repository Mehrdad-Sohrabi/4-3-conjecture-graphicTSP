import Poly.SectorPeak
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


variable (h : Oriented G a b A B S R f rank P p C) (z : Still A B S R Z C)
include h z

theorem Oriented.two_out (ho : (outgoing A B Z).card = 2) :
    ∃ v ∈ Z, 3 ≤ units (exits A v) (P v) := by
  have he := eq_of_subset_of_card_le z.subset (z.cut.trans ho.ge)
  apply h.costly z (card_pos.mp (by omega))
  intro e ha hz hb
  have hx : e ∈ Accounts.crosses A B S Z :=
    mem_filter.mpr ⟨mem_univ _,ha,z.sub hb,iff_of_false hz (not_not.mpr hb)⟩
  rw [← he] at hx
  exact (hz (mem_filter.mp hx).2.1).elim

theorem Oriented.to_root (hz : ¬Disjoint Z R) (ho : (outgoing A B Z).Nonempty) :
    (outgoing A B Z).card ≤ 1 ∧ ∃ v ∈ Z, 3 ≤ units (exits A v) (P v) := by
  obtain ⟨t,ht,hr⟩ := not_disjoint_iff.mp hz
  have stay := z.root ⟨t,hr⟩
  obtain ⟨e,he⟩ := id ho
  have outside (i) (hi : i ∈ outgoing A B Z) : B i ∈ S \ Z := by
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨z.stay _ ha,hb⟩
  obtain ⟨v,hv,hmin⟩ := exists_min_image (S \ Z) f ⟨_,outside e he⟩
  obtain ⟨hv₁,hv₂⟩ := mem_sdiff.mp hv
  have hv₃ : v ∉ R := fun hm => hv₂ ((card_le_one.mp z.unique t hr v hm) ▸ ht)
  obtain ⟨d,hd⟩ := ne_empty_iff_nonempty.mp (h.outlet v hv₁ hv₃)
  have ha : A d = v := (mem_filter.mp hd).2
  have ha' : A d ∈ S := ha.symm ▸ hv₁
  have hb := stay d ha'
  have hb' : B d ∈ Z := by
    by_contra hj
    have hl := h.lower d ha' hb
    rw [ha] at hl
    exact hl.not_ge (hmin _ (mem_sdiff.mpr ⟨hb,hj⟩))

  let L := Accounts.crosses A B S Z \ outgoing A B Z
  have outside' (i) (hi : A i ∈ S) (hi' : A i ∉ Z) (hj : B i ∈ Z) : i ∈ L := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi,z.sub hj,
      iff_of_false hi' (not_not.mpr hj)⟩,fun hh => hi' (mem_filter.mp hh).2.1⟩
  have hd' := outside' d ha' (by rwa [ha]) hb'
  have hh : L.card = (Accounts.crosses A B S Z).card - (outgoing A B Z).card :=
    card_sdiff_of_subset z.subset
  have hl := card_pos.mpr (show L.Nonempty from ⟨d,hd'⟩)
  have h₁ := card_pos.mpr ho
  have h₂ := z.cut
  refine ⟨by omega,h.costly z ho ?_⟩
  intro a ha₁ ha₂ ha₃ j hj
  have heq : a = d := card_le_one.mp (show L.card ≤ 1 by omega) a
    (outside' _ ha₁ ha₂ ha₃) d hd'
  rw [heq,ha]
  exact (hmin _ (outside j hj)).trans_lt (h.lower _ (z.sub (mem_filter.mp hj).2.1)
    (mem_sdiff.mp (outside j hj)).1)

end Poly.Layout.Mandate
