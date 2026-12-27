import Poly.KernelPay

/-! # Primitive leaf credit for the exact output law -/
namespace Poly.Kernel
open Finset GraphicTSP Gap.Adaptive Gap.Adaptive.Peripheral Gap.Adaptive.Network
open Poly.Coupling Poly.Coupling.Source Poly.Matching.Graph Direct
open scoped Classical
noncomputable section
variable {G : MGraph}

theorem kernel_profit (h : Primitive G) (hs : SimpleStars G) (hc : ThreeConnected G)
    (hn : G.NoBridge) (b : G.Edge) :
    2 ≤ potential G.card (Source.factors (G,b.val)) (Source.cycles G) := by
  let p := distribution (G,b.val)
  have hl : LeafSpec G p := (distribution_spec h hs hc hn b).1
  have ha := adapt hl
  let N := net h.wf b
  let t := Direct.right h.wf b
  obtain ⟨S,T,A,P,K,x,y,hcost⟩ := internal_estimate b (Direct.finish h b) h hs hc hn
  let o (i : Idx p) : O b t := (variations (Direct.finish h b) A P K).orient (x i) (y i)
  have ho (i : Idx p) : oriented (o i) := by
    intro e
    rcases N.edge (P.rank (x i) (y i)) e with ⟨he,hf⟩|⟨he,hf⟩
    · exact Or.inl ⟨congrArg Subtype.val he,congrArg Subtype.val hf⟩
    · exact Or.inr ⟨congrArg Subtype.val he,congrArg Subtype.val hf⟩
  have hcard : Fintype.card (V G) = G.card := by
    rw [Fintype.card_coe,List.toFinset_card_of_nodup h.wf.nodup]
    rfl
  have hsum : ∑ i : Idx p, weight p i *
      (3 * (o i).size Subtype.val (singles G p i)) ≤ 4 * (G.card : ℝ) - 6 := by
    rw [← hcard]
    exact hcost
  have hh (i : Idx p) :
      weight p i * (3 * (G.card : ℝ)) + 6 * (weight p i * G.numClasses (singles G p i)) ≤
      weight p i * (3 * (o i).size Subtype.val (singles G p i)) +
      6 * weight p i + 3 * (if singles G p i b then weight p i else 0) := by
    have hr := mul_le_mul_of_nonneg_left (per_row h.wf (ho i) (ha.perfect i)
      (size_single h.wf h.cubic hn hl i)) (ha.nonneg i)
    rw [mul_add,mul_add,mul_add,mul_ite,mul_one,mul_zero] at hr
    linarith
  have bound := sum_le_sum (s:=univ) (fun i _ => hh i)
  simp only [sum_add_distrib,← mul_sum,← sum_mul,ha.total,ha.marginals b,cycle_average hl] at bound
  change 2 ≤ (G.card : ℚ) + 4 - 6 * (complementLaw p).mean (fun x => (cycles G x : ℚ))
  apply Rat.cast_le (K:=ℝ) |>.mp
  push_cast
  linarith

end
end Poly.Kernel
