import Poly.MarkMenu

/-! # Handling an isolated center and a tree-branch ordinary member -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section

open Gap.Cover

theorem center_entry (hk : C.Ordinary k)
    (e d : ↥X.labels) (heq : X.outs k = {.inr e,.inr d})
    (h : X.PairAt C.coordinates k e d) : Menu X k (base k) := by
  let W := C.ordinary_wheel hk
  let p := W.port e.val
  let a := W.port d.val
  unfold Wiring.PairAt at h
  rw [C.coordinates_ordinary hk] at h
  obtain ⟨hne,hp,_,ha⟩ := h
  have he : part C.packing (X.start e) = k := (X.outgoing_iff k).mp (by rw [heq];simp)
  have hd : part C.packing (X.start d) = k := (X.outgoing_iff k).mp (by rw [heq];simp)
  have hpe : W.point p = X.a (.inr e) := X.port_start W _ he
  have had : W.point a = X.a (.inr d) := X.port_start W _ hd
  have hpa : W.point p ≠ W.point a := fun h => hne (W.atPos.injective (Subtype.ext h))
  have hne' : X.a (.inr e) ≠ X.a (.inr d) := by rwa [← hpe,← had]
  have hx := X.activate W C.subcubic hp
  by_cases hh : ∃ v ∈ fiber k, v ≠ W.point p ∧ v ≠ W.point a ∧ X.Active k v
  · obtain ⟨v,hv,h₁,h₂,hh⟩ := hh
    have hf : X.Free k := by
      refine ⟨v,hv,?_,X.one hk v hv,hh⟩
      simp [heq,← hpe,← had,h₁,h₂]
    have hs : X.Separate k := by
      intro i hi j hj
      change i ∈ X.outs k at hi
      change j ∈ X.outs k at hj
      simp only [heq,mem_insert,mem_singleton] at hi hj
      intro hh'
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · rfl
      · exact (hne' hh').elim
      · exact (hne' hh'.symm).elim
      rfl
    have houth : (X.outs k).card ≤ 2 := by rw [heq,card_pair (fun h => hne' (congrArg X.a h))]
    refine .inl (.inl ⟨not_plain hk,free_at (not_plain hk) houth hs hf
      (e:=.inr e) (by simp [heq]) ?_⟩)
    intro i hi _
    exact (X.one hk _ (mem_filter.mp hi).2.1).le
  push Not at hh
  have hs : W.Affordable p a 6 := by
    rcases ha with hc|hc|⟨t,h₁,h₂,ht⟩
    · exact W.close hne hc
    · exact W.chord_state hne hc
    exact (hh (W.point t) (W.atPos t).property (fun h => h₁ (W.atPos.injective (Subtype.ext h)))
      (fun h => h₂ (W.atPos.injective (Subtype.ext h))) (X.activate W C.subcubic ht)).elim
  have hc : (X.outs k).card = 2 := by
    rw [heq,card_pair (fun h => hne' (congrArg X.a h))]
  refine .inr (.inr (.inl (.inl ⟨W,p,a,6,hne,hx,hh,hs,?_⟩)))
  norm_num [exitFee,hc] <;> linarith


theorem good_entry (hk : C.Ordinary k) (hg : X.GoodAt k) : Menu X k (base k) := by
  have ht' := hg.nonring
  obtain ⟨hd,hl,hu,_⟩ := hg
  by_cases hc : (X.outs k).card = 2
  case neg => exact arm_entry (by omega)
  have ht := (ht' hc (not_plain hk) (no_ring_ordinary hk)).resolve_right (fun h => h.1 hk)
  rcases X.together_or_separate k hu with hs|⟨v,hv,hh⟩
  · obtain ⟨e,d,hne,heq⟩ := card_eq_two.mp hc
    have hn : X.a e ≠ X.a d := fun h => hne (hs (by rw [heq];simp) (by rw [heq];simp) h)
    by_cases ha : ∃ v ∈ fiber k, v ≠ X.a e ∧ v ≠ X.a d ∧ X.Active k v
    · obtain ⟨v,hv,h₁,h₂,ha⟩ := ha
      have hf : X.Free k := by
        refine ⟨v,hv,?_,X.one hk v hv,ha⟩
        simp [heq,h₁,h₂]
      refine .inl (.inl ⟨not_plain hk,free_at (not_plain hk) hu hs hf
        (e:=e) (by simp [heq]) ?_⟩)
      intro i hi _
      exact (X.one hk _ (mem_filter.mp hi).2.1).le
    push Not at ha
    exact .inr (.inr (.inr ⟨⟨⟨e,d,heq,hn,ht,X.one hk,ha⟩⟩,le_rfl⟩))
  refine .inr (.inl ⟨le_rfl,fun _ => ?_⟩)
  simp [Physical.charge,hc,hold_same hd hv hh ht]

theorem admissible_entry (hk : C.Ordinary k) (ht : X.Admissible k) : Menu X k (base k) := by
  rcases ht with ⟨hg,_⟩|ht
  · exact good_entry hk hg
  exact (no_ring_ordinary hk ht.2.1).elim

end
end Poly.Layout.Mandate
