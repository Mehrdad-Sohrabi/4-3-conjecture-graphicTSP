import Poly.SuppressFlags
import Poly.SuppressMachine

/-! # Physical prices on the computed kernel completion -/

namespace Poly.Suppress
open GraphicTSP Coupling Coupling.Stack Coupling.Stack.Bits Coupling.Source Coupling.Physical

variable {G H : MGraph} {r : List ℕ} {p q t v : ℕ} {X : Finset ℕ}

theorem price_two (hG : G.WF) (hc : G.IsConnected) (h : Trace G (H,r))
    (hJ : Cut.Kernel (addEdge H p q)) (hb : Cut.Block (addEdge H p q) X) :
    ∃ a b, computeTwo ((G,addEdge H p q),shifted r 1,0) = some (a,b) ∧
      a.1 = false ∧ b.1 = true ∧
      Accept G (fun i => terminals i p q) a ∧ Accept G (fun i => terminals i p q) b ∧
      a.2.sum + 2*b.2.sum + 6 ≤ 4*G.card := by
  let J := addEdge H p q
  let P := Source.evaluate J
  have ht := Cut.induction_spec hJ
  have hp : BitLaw P J.edges.length := (certified ht.bill.sound.1).2.1
  have hn : 1 ≤ G.card := (show 1 ≤ 2 by decide).trans (hJ.order.trans h.card)
  have hk : J.edges.length = 1 + H.edges.length := by simp [J,addEdge,add_comm]
  have ho : 2 * H.edges.length + J.card + 2 = 4 * H.card := by
    have hh : J.card * 3 = 2 * J.edges.length := hJ.edges
    have he : H.card = J.card := rfl
    omega
  let f (z : List Bool) := (bit 0 z,Bits.read (shifted r 1) z)
  have hh := trace_charge h hG hc hn hk ho hp (Cut.strict_credit hJ hb)
    (fun z hz => (two_flags h hJ.wf (ht.rows _ hz)).1) (bit 0)
  have hs : ((P.map f).map (Physical.build G)).prob Prod.fst true = 2/3 := by
    rw [Law.prob_mean,Law.mean_map,Law.mean_map]
    exact (Law.prob_mean P (bit 0) true).symm.trans (hp.marg 0 (by omega))
  have hy (z) (hz : z ∈ (P.map f).cells) :
      Pattern G (fun i => terminals i p q) z.value := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact (two_flags h hJ.wf (ht.rows _ hu)).2
  obtain ⟨a,b,e,ha,hb,hcost⟩ := dummy_bound ((hp.valid.map f).map _) hs hh
  exact ⟨a,b,e,ha.2.1,hb.2.1,witness_accepted hG hc hy ha.1,witness_accepted hG hc hy hb.1,hcost⟩

theorem price_three (hG : G.WF) (hc : G.IsConnected) (h : Trace G (H,r))
    (hJ : Cut.Kernel (Source.star H v p q t)) (hb : Cut.Block (Source.star H v p q t) X) :
    ∃ a b c, computeThree ((G,Source.star H v p q t),shifted r 3,0,1) = some (a,b,c) ∧
      a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧
      Accept G (trioT p q t) a ∧ Accept G (trioT p q t) b ∧ Accept G (trioT p q t) c ∧
      a.2.sum + b.2.sum + c.2.sum + 6 ≤ 4*G.card := by
  let J := Source.star H v p q t
  let P := Source.evaluate J
  have ht := Cut.induction_spec hJ
  have hp : BitLaw P J.edges.length := (certified ht.bill.sound.1).2.1
  have hn : 1 ≤ G.card :=
    (List.length_pos_iff_exists_mem.mpr ⟨_,(star_ends hJ.wf).first⟩).trans_le h.card
  have hk : J.edges.length = 3 + H.edges.length := by simp [J,Source.star]; omega
  have ho : 2 * H.edges.length + J.card + 2 = 4 * H.card := by
    have hh : J.card * 3 = 2 * J.edges.length := hJ.edges
    have he : H.card + 1 = J.card := rfl
    omega
  let f (z : List Bool) := (omission (0,1) z,Bits.read (shifted r 3) z)
  have hh := trace_charge h hG hc hn hk ho hp (Cut.strict_credit hJ hb)
    (fun z hz => (three_flags h hJ.wf (ht.rows _ hz)).1) (omission (0,1))
  have hu : Hub P J.edges.length [0,1,2] (omission (0,1)) := by
    refine ⟨⟨fun i => i.val,rfl,fun i => ?_⟩,fun z hz => star_state h.wf hJ.wf (ht.rows _ hz)⟩
    have := i.isLt
    change i.val < J.edges.length
    omega
  have hs (i) : ((P.map f).map (Physical.build G)).prob (spoke Prod.fst i) true = 2/3 := by
    rw [Law.prob_mean,Law.mean_map,Law.mean_map]
    exact (Law.prob_mean P (spoke (omission (0,1)) i) true).symm.trans (hu.prob hp i)
  have hy (z) (hz : z ∈ (P.map f).cells) : Pattern G (trioT p q t) z.value := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact (three_flags h hJ.wf (ht.rows _ hu)).2
  obtain ⟨a,b,c,e,ha,hb,hc',hcost⟩ := hub_bound ((hp.valid.map f).map _) hs hh
  exact ⟨a,b,c,e,ha.2.1,hb.2.1,hc'.2.1,witness_accepted hG hc hy ha.1,
    witness_accepted hG hc hy hb.1,witness_accepted hG hc hy hc'.1,hcost⟩

end Poly.Suppress
