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


structure Oriented (G : SimpleGraph (Fin n)) (a b A B : E → Fin n) (S R : Finset (Fin n))
    (f rank : Fin n → ℕ) (P : Fin n → Finset E) (p : I → ℝ) (C : I → E → Bool) : Prop where
  host : ∀ e, G.Adj (A e) (B e)
  down : Descends A B S rank
  flip : Flip a b A B S
  lower : ∀ e, A e ∈ S → B e ∈ S → f (B e) < f (A e)
  outlet : ∀ v ∈ S, v ∉ R → exits A v ≠ ∅
  best : ∀ v ∈ S, Best a b v (exits A v) (P v)
  law : SiteLaw A B S p C
  use : Equipped P S p C

variable (h : Oriented G a b A B S R f rank P p C)
include h

theorem Oriented.direct (hU : U ⊆ S) :
    Sector G A B S R U f rank p C (fun _ _ _ => 0) (2 * (bill U A P : ℝ)) := by
  obtain ⟨q,hq,hget⟩ := reserved_cost U A P
  let M := fun i => matrix A B (loads A U q (C i))
  have hm (i) : Local G A B U U (fun x => if x ∈ U then 1 else 0) (C i) (M i) := by
    refine loads_local h.host (fun e ha hb => by simp [ha,hb]) ?_
    intro T ht hn hd
    obtain ⟨v,hv⟩ := hn
    exact (disjoint_left.mp hd hv (ht hv)).elim
  refine ⟨M,fun i => (hm i).symm,fun i => (hm i).host,fun i => (hm i).parity,?_,
    fun i u v => by simpa using loads_reflect (S:=U) (fun e => (h.host e).ne) q (C i) u v,
    (loads_price (h.law.shrink hU) q).trans_le hq.le⟩

  intro i T hs hr v hv hu ht
  have he : ∃ e ∈ exits A v, C i e = true ∨ q e = true := by
    by_cases hn : (P v).Nonempty
    · obtain ⟨hc,hsub,_⟩ := (h.best v (hs hv)).sound hn
      obtain ⟨e,he,hh⟩ := h.use.1 i v (hs hv) hc
      exact ⟨e,hsub he,.inl hh⟩
    obtain ⟨e,he,hq'⟩ := hget v (h.outlet v (hs hv) (disjoint_left.mp hr hv)) hn
    exact ⟨e,he,.inr hq'⟩
  obtain ⟨e,he,hh⟩ := he
  have ha : A e = v := (mem_filter.mp he).2
  have hx : A e ∈ T := ha.symm ▸ hv
  refine ⟨_,hx,_,fun hj => ?_,matrix_uses _ _ _ e ?_,or_iff_not_imp_left.mpr (h.down e (hs hx))⟩
  · have hn := h.lower e (hs hx) (hs hj)
    rw [ha] at hn
    exact hn.not_ge (ht _ hj)
  simp only [loads,ha,hu,ite_true,copies]
  split_ifs <;> grind

end Poly.Layout.Mandate
