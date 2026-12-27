import Poly.SectorFloor
import Poly.SectorRebate
import Poly.RedRunLeafPass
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


open Poly.Layout.Physical.Remote
variable {x y : Fin n} {i j : E}
theorem leaf_passage (h : Oriented G a b A B S ∅ f rank P p C)
    (hz : Z ⊆ S) (hy : y ∈ Z) (hL : LeafPass Z x y i j P A B) :
    Passage A B Z ∅ f P C := by
  have hm : outgoing A B Z = P y := by
    rw [hL.pair]
    ext e
    simp only [exits,outgoing,mem_filter,mem_univ,true_and]
    exact ⟨fun hh => (hL.route _ hh.1).mp hh.2,fun he =>
      ⟨he.symm ▸ hy,(hL.route _ (he.symm ▸ hy)).mpr he⟩⟩
  refine ⟨fun _ => false,?_,?_⟩
  · have hx := h.floor hz
    simp only [inter_empty,card_empty,mul_zero,add_zero] at hx
    have hx' : 2 * (Z.card : ℝ) ≤ (bill Z A P : ℝ) := by exact_mod_cast hx
    simp only [price,Bool.false_eq_true,ite_false,sum_const,nsmul_eq_mul,hm,hL.size,Nat.cast_ofNat]
    linarith only [hx']
  intro _ t
  obtain ⟨e,he,hc⟩ := h.use.1 t y (hz hy) hL.size
  have he' : e ∈ outgoing A B Z := hm.symm ▸ he
  refine ⟨e,he',.inl hc,?_⟩
  obtain ⟨v,hv,hl⟩ := exists_min_image Z f ⟨y,hy⟩
  obtain ⟨d,hd⟩ := ne_empty_iff_nonempty.mp (h.outlet v (hz hv) (notMem_empty _))
  have ha : A d = v := (mem_filter.mp hd).2
  have hu : A d ∈ Z := ha.symm ▸ hv
  have hvy : v = y := ha.symm.trans ((hL.route _ hu).mp fun h' => by
    have := h.lower d (hz hu) (hz h')
    rw [ha] at this
    exact this.not_ge (hl _ h'))
  have heq : A e = y := (mem_filter.mp (hL.pair ▸ he : e ∈ exits A y)).2
  rwa [heq,← hvy]

end Poly.Layout.Mandate
