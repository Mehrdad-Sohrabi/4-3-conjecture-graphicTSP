import Poly.Final
import Poly.RelabelCover

/-! # Local rounding is the outstanding step

Even the defect bound disappears from the hypotheses of this reduction.
The machine computes the cover and defect from the vertices and edges of
the block before running the supplied rounding code.
-/
namespace Poly.Block
open GraphicTSP Turing.MultiTapeTM ComputableInPolyTime

abbrev Data := Call × Trim.Record
abbrev encData := encPair encCall Trim.ERecord
abbrev Design := Data → Charges.Input
abbrev Draw := Data × List Bool → List ℕ
def collect (x : Call) : Data := (x,localCover x)
def prepare (f : Design) (x : Call) := f (collect x)
def recover (g : Draw) (x : Call × List Bool) := g (collect x.1,x.2)

theorem collect_time : ComputableInPolyTime collect encCall encData :=
  id'.prod localCover_time

def Works (f : Design) (g : Draw) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} (L : Chart G b),
    let H := ofSimpleGraph G
    (H.sub b.2.1 b.2.2).Nonsep → 4 ≤ b.2.1.length →
    ∀ C : Gap.Cover L.labelled, ∀ d : Trim.Record, Trim.Recorded d C →
      let data := ((H,b),d)
      let p := f data
      p.1.WF ∧ p.1.NoBridge ∧ (∀ v ∈ p.2.1, p.1.deg v = 3) ∧
      Charges.fits p.1 p.2.2 ∧
      (Charges.budget p.2.2 : ℝ) + 4 ≤ 4 * (b.2.1.length : ℝ) + 2 * C.defect ∧
      ∀ u : List Bool, p.1.EvenOn p.2.1 (p.1.bits u) →
        let l := g (data,u)
        Realizes H b l ∧ (H.size (H.mult l) : ℚ) ≤ Charges.actual p.2.2 u

theorem after_cover {f : Design} {g : Draw}
    (hf : ComputableInPolyTime f encData Charges.encIn)
    (hg : ComputableInPolyTime g (encPair encData encBoolList) (encList encUnary))
    (hs : Works f g) : Solves (tour (procedure (prepare f) (recover g))) := by
  refine assemble (hf.comp collect_time)
    (hg.comp ((collect_time.comp (fst _ _)).prod (snd _ _))) ?_
  intro n G hn hc H b hb hnsep hlarge
  have hz : 0 ∈ H.verts := List.mem_range.mpr (by omega : 0 < n)
  have hB := isBlocksAlg_blocks.2 _ _ (wf_ofSimpleGraph G)
    (isSimpleConn_ofSimpleGraph (by omega) hc).2.1 hz
  let L := chart hB hb
  obtain ⟨C,hC,hd⟩ := localCover_spec L hnsep hlarge
  obtain ⟨hw,hb',h3,hf',hp,he⟩ := hs L hnsep hlarge C _ hC
  refine ⟨hw,hb',h3,hf',?_,he⟩
  intro w hw'
  have h := hd w hw'
  exact hp.trans (by linarith)

end Poly.Block
