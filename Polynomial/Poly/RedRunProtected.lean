import Poly.RedRunSinks

/-! # Positive allowance when a pair is protected at the thin terminal -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
  {k r : C.Piece} {p q t c : ↥(fiber k)} {S : Finset ↥(fiber k)}


theorem red_away_bad (X : Wiring C.packing G) (hr : C.RingMember k)
    (ha : ∀ i ∈ corners C k, i ≠ p → i ≠ t → (neigh (Contraction.inside k) i).card = 3)
    (hne : p ≠ q) (dp : (neigh (Contraction.inside k) p).card = 2)
    (hq : ¬CanThin (Contraction.inside k) q) (hc : Inner p q c)
    (hi : ¬ Interior (Contraction.inside k) p q) :
    ∃ S, Rich (Contraction.inside k) S ∧ p ∉ S ∧ q ∉ S ∧ t ∉ S := by
  let H := Contraction.inside k
  have hn := nonplain_ring k hr
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hb := X.internal_connected k hn
  obtain ⟨dq,eq⟩ := red_not_thin X hr hq
  obtain ⟨U,hu,hcu⟩ := Slice.exists_of_inner H hc
  have hqp := hu.no_terminal_edge hi hb hd hne dp ⟨_,hcu⟩
  obtain ⟨x,hx,y,hy,hxy,hqx,hqy⟩ := ring_pair hn q dq
  have contact (i) (hi' : i ∈ corners C k) (he : H.Adj q i) (ht : i ≠ t) :
      ∃ S, Rich H S ∧ p ∉ S ∧ q ∉ S ∧ i ∈ S := by
    have hip : i ≠ p := fun h => hqp (h ▸ he)
    exact contact_shore hi hb hd hne dp eq ⟨hip,he.ne.symm⟩ (ha i hi' hip ht) he
  by_cases hxt : x = t
  · obtain ⟨S,hs,hps,hqs,hys⟩ := contact y hy hqy (hxt ▸ hxy.symm)
    refine ⟨S,hs,hps,hqs,?_⟩
    intro ht
    have h := retain_one hb (mem_compl.mpr hqs)
      (by rw [Shore.flip,hs.1]) dq hxy hqx hqy
    exact h.elim (fun h => mem_compl.mp h (hxt.symm ▸ ht)) (fun h => mem_compl.mp h hys)
  obtain ⟨S,hs,hps,hqs,hxs⟩ := contact x hx hqx hxt
  by_cases hts : t ∈ S
  · have hyt : y ≠ t := by
      intro hyt
      have h := retain_one hb (mem_compl.mpr hqs)
        (by rw [Shore.flip,hs.1]) dq hxy hqx hqy
      exact h.elim (fun h => mem_compl.mp h hxs) (fun h => mem_compl.mp h (hyt.symm ▸ hts))
    obtain ⟨T,ht,hpt,hqt,hyt'⟩ := contact y hy hqy hyt
    refine ⟨T,ht,hpt,hqt,?_⟩
    intro htt
    have h₁ := hb (S ∩ T) t (mem_univ _) (mem_inter.mpr ⟨hts,htt⟩) q (mem_univ _) (by simp [hqs])
    have h₂ := submod (Blocks.part C.packing (fiber k)) S T
    rw [hs.1,ht.1] at h₂
    have h := retain_one hb (show q ∈ Sᶜ ∩ Tᶜ by simp [hqs,hqt]) (by omega) dq hxy hqx hqy
    simp [hxs,hyt'] at h
  exact ⟨S,hs,hps,hqs,hts⟩

end Poly.Layout.Physical
