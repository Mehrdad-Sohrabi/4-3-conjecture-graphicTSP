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


/-- Orientation and signal conditions at a two-edge shore. -/
structure Still (A B : E → Fin n) (S R Z : Finset (Fin n)) (C : I → E → Bool) : Prop where
  sub : Z ⊆ S
  live : Z.Nonempty
  stay : ∀ e, A e ∈ Z → B e ∈ S
  cut : (Accounts.crosses A B S Z).card ≤ 2
  quiet : ∀ v ∈ Z, ∀ i, Even (Accounts.marks A B S (C i) v)
  root : R.Nonempty → ∀ e, A e ∈ S → B e ∈ S
  unique : R.card ≤ 1

variable (h : Oriented G a b A B S R f rank P p C) (z : Still A B S R Z C)
include z

theorem Still.subset : outgoing A B Z ⊆ Accounts.crosses A B S Z := by
  intro e he
  obtain ⟨_,ha,hb⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ _,z.sub ha,z.stay _ ha,iff_of_true ha hb⟩

include h

theorem Oriented.costly (ho : (outgoing A B Z).Nonempty)
    (ht : ∀ e, A e ∈ S → A e ∉ Z → B e ∈ Z →
      ∀ j ∈ outgoing A B Z, f (A e) < f (A j)) :
    ∃ v ∈ Z, 3 ≤ units (exits A v) (P v) := by
  obtain ⟨e,he⟩ := ho
  let L := Z.filter fun v => exits A v ≠ ∅
  have hm (d : E) (hd : A d ∈ Z) : A d ∈ L :=
    mem_filter.mpr ⟨hd,ne_empty_iff_nonempty.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
  have hx := hm e (mem_filter.mp he).2.1
  obtain ⟨v,hv,hmax⟩ := exists_max_image L f ⟨_,hx⟩
  obtain ⟨hv',hne⟩ := mem_filter.mp hv

  have hno (d) (ha : A d ∈ S) (hb : B d = v) : False := by
    have hl := h.lower d ha (hb.symm ▸ z.sub hv')
    rw [hb] at hl
    by_cases hz : A d ∈ Z
    · exact hl.not_ge (hmax _ (hm d hz))
    exact hl.not_ge ((ht d ha hz (hb.symm ▸ hv') e he).le.trans (hmax _ hx))
  have hall : Missing.inner A B S v = exits A v := by
    ext d
    simp only [Missing.inner,inc,exits,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨h|h,hd,hd'⟩
      · exact h
      exact (hno d hd h).elim
    intro hd
    have hj : A d ∈ Z := hd.symm ▸ hv'
    exact ⟨.inl hd,z.sub hj,z.stay _ hj⟩
  refine ⟨v,hv',h.peak (z.sub hv') hne ?_⟩
  intro i
  rw [← hall]
  exact z.quiet v hv' i

end Poly.Layout.Mandate
