import Poly.BlockValue
import Poly.LocalGraph
import GraphicTSP.Found.Sol.Exact

/-! # An actual solver for blocks with bounded edge count

The cap is a constant of the algorithm. BSS searches at most 3^cap
multiplicity vectors per call. There is no bound on the number of
blocks or on the total number of vertices.
-/
namespace Poly.Block
open GraphicTSP Turing.MultiTapeTM ComputableInPolyTime

def exactBlock (k : ℕ) : Routine := fun x =>
  (exactConn k (x.1,x.2.2.1,[])).getD []

theorem exact_time (k : ℕ) :
    ComputableInPolyTime (exactBlock k) encCall (encList encUnary) := by
  have h : ComputableInPolyTime (fun x : MGraph × Entry => (x.1,x.2.2.1,([] : List ℕ)))
      encCall encPathsIn := by
    unfold encCall encEntry encPathsIn
    polytime
  exact optionGetDWithInput ((isExactConnAlg_exactConn k).1.comp h) (const [])

variable {H : MGraph} {bs : Entries} {r : ℕ} {b : Entry}

theorem induced (hw : H.WF) (hb : BlocksOK H r bs) (hm : b ∈ bs) :
    (H.insideIdx b.2.1).Perm b.2.2 := by
  have hn := (List.nodup_flatMap.mp (hb.2.1.nodup_iff.mpr List.nodup_range)).1 b hm
  unfold MGraph.insideIdx
  rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hn]
  intro i
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine ⟨?_,(hb.1 b hm).2.2.2.2.1 i⟩
  rintro ⟨hi,hl,hr⟩
  let e : H.Edge := ⟨i,hi⟩
  change (H.endsN i).1 ∈ b.2.1 at hl
  change (H.endsN i).2 ∈ b.2.1 at hr
  obtain ⟨a,ha,he⟩ := entry_of_index hb i hi
  by_cases h : a = b
  · exact h ▸ he
  obtain ⟨p,heq,hc⟩ := extend (before hw hb) (fun a h => (hb.1 a h).1) b hm
    (fun v => v = (H.endsN i).1)
  obtain ⟨_,hx,hy⟩ := (hb.1 a ha).2.2.2.2.1 i he
  have ht : p (H.endsN i).1 ↔ p (H.endsN i).2 := (hc a ha h _ hx).trans (hc a ha h _ hy).symm
  have hends : (H.endsN i).2 = (H.endsN i).1 := (heq _ hr).mp (ht.mp ((heq _ hl).mpr rfl))
  rw [MGraph.endsN_eq hi] at hends
  exact (hw.fst_ne_snd e hends.symm).elim

theorem realizes_of_conn {l : List ℕ} (hs : H.IsConnOdd (H.mult l) b.2.1 [])
    (hv : ∀ i ∈ b.2.2, (H.endsN i).1 ∈ b.2.1 ∧ (H.endsN i).2 ∈ b.2.1) :
    Realizes H b l := by
  constructor
  · intro v _
    by_cases hm : v ∈ b.2.1
    · have h := hs.2.2 v hm
      simp only [List.not_mem_nil,iff_false] at h
      rw [Nat.even_iff]
      omega
    have hzero : H.degOf (H.mult l) v = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      split
      · rename_i hi
        by_contra! h
        obtain ⟨hx,hy⟩ := hs.1 e (Nat.pos_of_ne_zero h)
        rcases hi with rfl|rfl <;> contradiction
      rfl
    rw [hzero]
    exact Even.zero
  · intro e he
    have ht := hv _ he
    rw [MGraph.endsN_eq e.isLt] at ht
    exact hs.2.1 _ ht.1 _ ht.2

end Poly.Block
