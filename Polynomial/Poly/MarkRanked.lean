import Poly.MarkCenter
import Poly.MarkBalance

/-! # Ordinary prices for one complete ranked ear -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section

variable {K T U D A : Finset C.Piece} {side : Edge C.packing M → Bool} {B : Finset (Edge C.packing M)}

lemma ranked_settles (hr : Ranked C.mixed X.labels K side X.rank U B)
    (hc : X.Control U B) (ht : ∀ i ∈ U, ∀ j ∉ A, X.rank j < X.rank i)
    (hk : Private (Separation.graph (Ear.host C.packing M)) Aᶜ K) : Settles X (U.filter C.Ordinary) := by
  cases hr with
  | @one D q L hs hd =>
    obtain ⟨hdown,h₁,h₂,e,d,he,hd,hout⟩ := X.classify L hc hd
    apply settled
    intro k hm
    obtain ⟨hm,ho⟩ := mem_filter.mp hm
    by_cases hn : k = q.val
    · subst k
      apply center_entry ho e d hout
      unfold Wiring.PairAt
      rw [he,hd]
      rw [C.mixed_ordinary ho] at hs
      exact hs
    exact arm_entry (h₁ _ hm hn)
  | @two D q L i hq hi hu hn hh hd =>
    obtain ⟨hdown,h₁,h₂,_⟩ := X.classify L hc hd
    have hq' := C.mixed_three hq
    have hh' := C.mixed_three hh
    rw [C.mixed_ordinary hq'] at hq
    rw [C.mixed_ordinary hh'] at hh
    rw [C.coordinates_ordinary hq'] at hq
    rw [C.coordinates_ordinary hh'] at hh
    have hi' : Menu X q.val (base q.val + 1) := by
      refine .inr (.inr (.inl (odd_entry (C.ordinary_wheel hq') hq ?_)))
      norm_num [exitFee,h₂] <;> linarith
    have hj' : Menu X (L.head i) (base (L.head i) - 1) := by
      refine .inr (.inr (.inl (odd_entry (C.ordinary_wheel hh') hh ?_)))
      norm_num [exitFee,h₁ _ hu hn] <;> linarith
    refine Settles.join (U:={q.val,L.head i})
      (insert_subset (mem_filter.mpr ⟨L.center,hq'⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hu,hh'⟩)))
      (Mandate.twin hn.symm hi' hj') ?_
    apply settled
    intro k hm
    obtain ⟨hm,hne⟩ := mem_sdiff.mp hm
    obtain ⟨hm,ho⟩ := mem_filter.mp hm
    exact arm_entry (h₁ _ hm fun he => hne (mem_insert.mpr (.inl he)))
  | @three k B he hh hf ha =>
    subst K
    obtain ⟨hdown,h₃⟩ := X.triple hc ht hk hf
    have ho := C.mixed_three hh
    rw [C.mixed_ordinary ho] at hh hf ha
    apply settled
    intro x hx
    rw [mem_singleton.mp (mem_filter.mp hx).1]
    rw [C.coordinates_ordinary ho] at hh hf ha
    apply spoke_entry (C.ordinary_wheel ho) hh (X.only_out ht hk) h₃
    obtain ⟨p,a,c,hp,hc,hn,he⟩ := card_eq_three.mp hf.2.1
    exact ⟨p,a,c,hp,hc,hn,ha _ (by rw [he];simp),ha _ (by rw [he];simp),ha _ (by rw [he];simp)⟩


end
end Poly.Layout.Mandate
