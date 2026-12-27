import Gap.JoinReturn

/-! # A root rule pays for any two exits with one extra allowance -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k r : C.Piece}
open Circle.Stem
variable (X : Wiring C.packing G) (k : C.Piece)

variable {t : V} {r : X.Wire → Bool}

lemma reconnect_cost {I : Type} [Fintype I] (p : I → ℝ) (B : I → X.Wire → Bool)
    (m : I → Piece V) (hs : ∑ i, p i = 1)
    (hm : ∀ e ∈ X.outs k, (∑ i, if B i e then p i else 0) = 2/3)
    (hc : (∑ i, p i * (3 * length (m i))) ≤ base k - 4)
    (hp : (∑ e ∈ X.outs k, price r e) ≤ 6) :
    ∑ i, p i * (3 * length (X.reconnect k r (B i) (m i))) ≤ base k + 2 := by
  simp_rw [reconnect_length,mul_add]
  rw [sum_add_distrib]
  have he : (∑ i, p i * (3 * ∑ e ∈ X.outs k, (copies r (B i) e : ℝ))) =
      ∑ e ∈ X.outs k, price r e := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e he => mean_direct p B hs r e (hm e he)
  linarith

lemma refund (ht : t ∈ fiber k) (hd : X.Down k) (hl : 1 ≤ (X.outs k).card)
    (hu : (X.outs k).card ≤ 2)
    (h : (X.reset k).Accountable k {t} (base k - 4)) : X.Accountable k ∅ (base k + 2) := by
  obtain ⟨r,hr,he⟩ := X.reserve (card_pos.mp hl)
  have hp : (∑ e ∈ X.outs k, price r e) ≤ 6 := by
    rw [he]
    have h : ((X.outs k).card : ℝ) ≤ 2 := by exact_mod_cast hu
    linarith
  rcases h with ⟨P,hP,h⟩|h
  · left
    have hf : Flip (X.reset k).a (X.reset k).b X.a X.b univ := by
      intro e
      have := X.reset_swap k e
      grind
    refine ⟨P,fun v hv => ⟨by rw [← X.reset_inc k];exact (hP v hv).1,
      hf.safe (hP v hv).2⟩,?_⟩
    intro I inst p B hw hh
    have h₀ : SiteLaw (X.reset k).a (X.reset k).b (fiber k) p B :=
      ⟨hw.pos,hw.prob,fun i v => by rw [X.reset_inc];exact hw.even i v,
        fun e he => hw.marginal _ (X.reset_tail k e he)⟩
    obtain ⟨m,hm,hc⟩ := h p B h₀ hh
    exact ⟨_,fun i => X.reconnect_local k hd ht hr (hm i),
      X.reconnect_cost k p B m hw.prob (fun e he => hw.marginal _ (mem_filter.mp he).2.1) hc hp⟩

  right
  apply Source.Mobile.map h
  rintro I inst p D _ hw ⟨B,m,he,heven,hm,hc⟩
  refine ⟨B,_,he,?_,fun i => X.reconnect_local k hd ht hr (hm i),?_⟩
  · intro i v hv
    have hh := heven i v hv
    rw [Source.chosen,X.reset_inc] at hh
    exact hh
  apply X.reconnect_cost k p B m hw.prob _ hc hp
  intro e he'
  obtain ⟨d,rfl,_⟩ := X.face_exit he'
  simp_rw [he]
  exact hw.marginal d

end Gap.Ear.Wiring

