import Poly.RelabelConnected
import Poly.RelabelLP

/-! Correctness of the binary graph-to-cover routine on any large block
produced by the actual block decomposition. The block chart is used only
to prove the statement. Its data are recovered from the input lists. -/
namespace Poly.Block
open GraphicTSP
variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} {r : ℕ} {bs : Entries}

theorem localCover_spec (L : Chart G b)
    (hs : ((ofSimpleGraph G).sub b.2.1 b.2.2).Nonsep) (hn : 4 ≤ b.2.1.length) :
    ∃ C : Gap.Cover L.labelled, Trim.Recorded (localCover (ofSimpleGraph G,b)) C ∧
      ∀ w : ℕ → ℝ, LocalLP (ofSimpleGraph G) b w →
        (C.defect : ℝ) ≤ 2 * ((b.2.2.map w).sum - b.2.1.length) := by
  rw [localCover,L.relabel_eq]
  obtain ⟨C,hc,hd⟩ := Trim.data_machine.2 (L.two hs hn) hn
  exact ⟨C,hc,fun w hw => hd.trans (mul_le_mul_of_nonneg_left
    (by linarith [L.lp_bound hw]) (by norm_num))⟩

theorem localCover_ok (hb : BlocksOK (ofSimpleGraph G) r bs) (hm : b ∈ bs)
    (hn : 4 ≤ b.2.1.length) :
    let result := localCover (ofSimpleGraph G,b)
    (∃! C : Gap.Cover (chart hb hm).labelled, Trim.Recorded result C) ∧
    ∀ w : ℕ → ℝ, LocalLP (ofSimpleGraph G) b w →
      (result.2.1 : ℝ) ≤ 2 * ((b.2.2.map w).sum - b.2.1.length) := by
  obtain ⟨C,hc,hd⟩ := localCover_spec (chart hb hm) (hb.1 b hm).2.2.2.2.2 hn
  exact ⟨⟨C,hc,fun D hd => hd.1.unique hc.1⟩,fun w hw => hc.2.1 ▸ hd w hw⟩

theorem localCover_blocks :
    RunsInPolyTime encCall Trim.ERecord localCover ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ} {bs : Entries}
      (hb : BlocksOK (ofSimpleGraph G) r bs) {b : Entry} (hm : b ∈ bs),
      4 ≤ b.2.1.length →
      let result := localCover (ofSimpleGraph G,b)
      (∃! C : Gap.Cover (chart hb hm).labelled, Trim.Recorded result C) ∧
      ∀ w : ℕ → ℝ, LocalLP (ofSimpleGraph G) b w →
        (result.2.1 : ℝ) ≤ 2 * ((b.2.2.map w).sum - b.2.1.length) :=
  ⟨localCover_machine,by intro n G r bs hb b hm hn; exact localCover_ok hb hm hn⟩

end Poly.Block
