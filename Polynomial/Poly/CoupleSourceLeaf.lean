import Poly.CoupleSource

/-! # The primitive matching procedure supplies valid bit-vector leaves -/

namespace Poly.Coupling.Source
open Stack Stack.Bits GraphicTSP Poly.Matching.Graph
open Gap.Adaptive Gap.Adaptive.Peripheral

variable {G : MGraph} {p : Law Bits.Vector}

theorem leaf_third (h : LeafSpec G p) (i : ℕ) (hi : i < G.edges.length) :
    p.prob (bit i) true = 1/3 := by
  have he : 3 * score (indicator (bit i) true) p.cells = p.den := h.third ⟨i,hi⟩
  have hd : (p.den : ℚ) ≠ 0 := by exact_mod_cast h.valid.den_pos.ne'
  rw [Law.prob,div_eq_div_iff hd (by norm_num),one_mul,mul_comm]
  exact_mod_cast he

theorem negate_bit (x : Bits.Vector) (i : ℕ) (hi : i < x.length) :
    bit i (negateMask x) = !(bit i x) := by
  simp [bit,negateMask,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem leaf_bits (h : LeafSpec G p) : BitLaw (complementLaw p) G.edges.length := by
  refine ⟨h.valid.map _,?_,?_⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    change (u.value.map Bool.not).length = _
    rw [List.length_map,(h.perfect _ hu).1]
  intro i hi
  have ht : p.prob (bit i) false = 2/3 := by
    rw [h.valid.false_prob,leaf_third h i hi]
    norm_num
  rw [← ht,complementLaw,Law.prob_mean,Law.mean_map,Law.prob_mean]
  refine Law.mean_congr _ fun z hz => ?_
  rw [negate_bit z.value i (by rwa [(h.perfect _ hz).1])]
  simp

theorem leaf_factors (hG : G.WF) (hc : G.IsCubic) (hb : G.NoBridge) (h : LeafSpec G p) :
    FactorSpec hG (complementLaw p) := by
  have hu := leaf_bits h
  refine ⟨hu.valid,?_,fun e => hu.marg e.val e.isLt,?_,h.bits⟩
  · intro z hz C hC
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hlen,hM⟩ := h.perfect u hu
    have he : (fun e => e ∈ active G u.value) = G.edgeSet u.value := by
      ext
      simp [active,MGraph.edgeSet]
    have hpm := (perfect_iff hG (active G u.value)).mpr (he.symm ▸ hM)
    have hn : active G (negateMask u.value) = (active G u.value)ᶜ := by
      ext e
      have hi := negate_bit u.value e.val (by rw [hlen]; exact e.isLt)
      simpa [active,bit] using hi
    change (C ∩ active G (negateMask u.value)).card = 2
    rw [hn,← Finset.sdiff_eq_inter_compl]
    have ht := Finset.card_sdiff_add_card_inter C (active G u.value)
    have hs : (C ∩ active G u.value).card = 1 := hpm.star C hC
    have hc' := (cubic_system hG hc hb).degree C hC
    omega
  rw [complementLaw,Law.length_map]
  exact h.rows

/-- No matching, distribution or auxiliary oracle is supplied here. -/
theorem primitive_factors (h : Primitive G) (hs : SimpleStars G)
    (hc : ThreeConnected G) (hn : G.NoBridge) (b : G.Edge) :
    let p := factors (G,b.val)
    BitLaw p G.edges.length ∧ FactorSpec h.wf p := by
  have hp := (Kernel.distribution_spec h hs hc hn b).1
  exact ⟨leaf_bits hp,leaf_factors h.wf h.cubic hn hp⟩

end Poly.Coupling.Source
