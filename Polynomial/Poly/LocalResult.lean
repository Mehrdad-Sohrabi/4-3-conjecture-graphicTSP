import Poly.LocalPlan
import Poly.LocalExact

namespace Poly.Block
open GraphicTSP Turing.MultiTapeTM ComputableInPolyTime
variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} {r k : ℕ} {bs : Entries}

def Good (H : MGraph) (b : Entry) (l : List ℕ) (w : ℕ → ℝ) :=
  Realizes H b l ∧ InBudget H b l w

theorem bounded_entry (hg : Gap.BlockBound)
    (hb : BlocksOK (ofSimpleGraph G) r bs) (hm : b ∈ bs)
    (hk : b.2.2.length ≤ k) {w : ℕ → ℝ} (hw : LocalLP (ofSimpleGraph G) b w) :
    Good (ofSimpleGraph G) b (exactBlock k (ofSimpleGraph G,b)) w := by
  let H := ofSimpleGraph G
  have hH : H.WF := wf_ofSimpleGraph G
  have L := chart hb hm
  obtain ⟨m,hc,he⟩ := L.exists_local hg hw
  have hcap : (H.insideIdx b.2.1).length ≤ k := (induced hH hb hm).length_eq.trans_le hk
  have h := (isExactConnAlg_exactConn k).2 H b.2.1 [] hH L.nodup L.vertices hcap
  change Good H b ((exactConn k (H,b.2.1,[])).getD []) w
  cases hl : exactConn k (H,b.2.1,[]) with
  | none =>
    rw [hl] at h
    exact (h m hc).elim
  | some l =>
    rw [hl] at h
    obtain ⟨_,_,ht,hmin⟩ := h
    refine ⟨realizes_of_conn ht (fun i hi => (L.ok i hi).2),?_⟩
    have ha : (H.size (H.mult l) : ℝ) ≤ H.size m := by exact_mod_cast hmin m hc
    change 3 * (H.size (H.mult l) : ℝ) + save b ≤ _
    change 3 * (H.size m : ℝ) + save b ≤ _ at he
    linarith

theorem batch_bound (f : Routine) (hn : 4 ≤ n) (hc : G.Connected)
    (h : ∀ b ∈ blocks (ofSimpleGraph G,0), ∀ w : ℕ → ℝ,
      LocalLP (ofSimpleGraph G) b w → Good (ofSimpleGraph G) b (f (ofSimpleGraph G,b)) w) :
    IsTourOutput G (tour f (graphInput G)) ∧
    ((tour f (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  let H := ofSimpleGraph G
  let bs := blocks (H,0)
  have hw : H.WF := wf_ofSimpleGraph G
  have hc' : H.IsConnected := (isSimpleConn_ofSimpleGraph (by omega) hc).2.1
  have hr : 0 ∈ H.verts := List.mem_range.mpr (by omega : 0 < n)
  have hb : BlocksOK H 0 bs := isBlocksAlg_blocks.2 H 0 hw hc' hr
  have hn' : 4 ≤ H.card := by simpa [H,card_ofSimpleGraph] using hn
  have hh : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  obtain ⟨x,hx,he⟩ := Gap.LP_attained ((Gap.feasible_iff_connected hh).mpr hc)
  have ht (b) (hm : b ∈ bs) := h b hm (weights G x) (projection hx hb hm)
  have hp := combine_bound (f:=f) (H:=H) (bs:=bs) (w:=weights G x)
    (fun b hm => (ht b hm).2)
  rw [(hb.2.1.map (weights G x)).sum_eq,global_cost hx,he,← length_group] at hp
  have hm : group f H bs ∈ supply f (graphInput G) := by
    simp [supply,batch,GraphicTSP.Input.mgraphOfInput_graphInput,H,bs]
  have hwlk := finish_spec (by omega) hc (supply f (graphInput G))
  have hz := hwlk.2.2 _ hm (combine_tour hc' hb fun b hm' => (ht b hm').1)
  refine ⟨hwlk.1,?_⟩
  rw [Int.le_floor]
  push_cast
  have he' : ((tour f (graphInput G)).length : ℝ) ≤ (group f H bs).sum :=
    Nat.cast_le.mpr hz
  linarith [saves hn' hb]

def Bounded (G : SimpleGraph (Fin n)) (k : ℕ) :=
  ∀ b ∈ blocks (ofSimpleGraph G,0), b.2.2.length ≤ k

theorem bounded (hg : Gap.BlockBound) (k : ℕ) :
    RunsInPolyTime encGraphInput encVertexList (tour (exactBlock k)) ∧
    ∀ {m : ℕ} (F : SimpleGraph (Fin m)), 4 ≤ m → F.Connected →
    Bounded F k ∨ 3*(m:ℝ) ≤ 2*Gap.LP F + 1 →
    IsTourOutput F (tour (exactBlock k) (graphInput F)) ∧
    ((tour (exactBlock k) (graphInput F)).length : ℤ) ≤ ⌊4 * (Gap.LP F - 1) / 3⌋ := by
  refine ⟨tour_machine (exact_time k),?_⟩
  intro m F hn hc h
  rcases h with h|h
  · apply batch_bound _ hn hc
    intro b hm w hw
    have hr : 0 ∈ (ofSimpleGraph F).verts := List.mem_range.mpr (by omega : 0 < m)
    have hb := isBlocksAlg_blocks.2 _ _ (wf_ofSimpleGraph F)
      (isSimpleConn_ofSimpleGraph (by omega) hc).2.1 hr
    exact bounded_entry hg hb hm (h b hm) hw
  exact ⟨(finish_spec (by omega) hc _).1,high_lp hn hc h _⟩

end Poly.Block
