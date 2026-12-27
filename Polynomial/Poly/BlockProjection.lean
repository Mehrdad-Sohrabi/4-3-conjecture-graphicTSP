import Poly.BlockCapacity

namespace Poly.Block
open GraphicTSP Finset
open scoped Classical
variable {H : MGraph} {b : Entry} {bs : Entries} {r : ℕ}

theorem entry_of_index (hb : BlocksOK H r bs) (i : ℕ) (hi : i < H.edges.length) :
    ∃ a ∈ bs, i ∈ a.2.2 := by
  apply List.mem_flatMap.mp
  exact hb.2.1.mem_iff.mpr (List.mem_range.mpr hi)

theorem restrict_sum (hw : H.WF) (hb : BlocksOK H r bs) (hm : b ∈ bs)
    (s : ℕ → Prop) (w : ℕ → ℝ) :
    ∃ p : ℕ → Prop, (∀ v ∈ b.2.1, p v ↔ s v) ∧
      ((List.range H.edges.length).map (amount H p w)).sum =
        (b.2.2.map (amount H s w)).sum := by
  obtain ⟨p,he,hc⟩ := extend (before hw hb) (fun a ha => (hb.1 a ha).1) b hm s
  have hn := (List.nodup_flatMap.mp (hb.2.1.nodup_iff.mpr List.nodup_range)).1 b hm
  refine ⟨p,he,?_⟩
  rw [← List.sum_toFinset _ List.nodup_range,← List.sum_toFinset _ hn]
  have ha (t) (ht : t ∈ bs) (i) (hi : i ∈ t.2.2) :
      i < H.edges.length ∧ (H.endsN i).1 ∈ t.2.1 ∧ (H.endsN i).2 ∈ t.2.1 :=
    (hb.1 t ht).2.2.2.2.1 i hi
  trans ∑ i ∈ b.2.2.toFinset, amount H p w i
  · symm
    refine sum_subset (fun i hi => List.mem_toFinset.mpr
      (List.mem_range.mpr (ha b hm _ (List.mem_toFinset.mp hi)).1)) ?_
    intro i hi hout
    obtain ⟨a,ha',hi'⟩ := entry_of_index hb i (List.mem_range.mp (List.mem_toFinset.mp hi))
    have hne : a ≠ b := by rintro rfl; exact hout (List.mem_toFinset.mpr hi')
    obtain ⟨_,hl,hr⟩ := ha a ha' i hi'
    rw [amount,ite_eq_left ((hc a ha' hne _ hl).trans (hc a ha' hne _ hr).symm)]
  · apply sum_congr rfl
    intro i hi
    obtain ⟨_,hl,hr⟩ := ha b hm i (List.mem_toFinset.mp hi)
    exact if_congr (iff_congr (he _ hl) (he _ hr)) rfl rfl

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → Fin n → ℝ}

theorem projection (hx : Gap.Feasible G x)
    (hb : BlocksOK (ofSimpleGraph G) r bs) (hm : b ∈ bs) :
    LocalLP (ofSimpleGraph G) b (weights G x) := by
  refine ⟨fun i _ => ?_,?_⟩
  · unfold weights
    split
    · exact hx.nonneg _ _
    · exact le_rfl
  intro s hi hj
  obtain ⟨i,hi,hsi⟩ := hi
  obtain ⟨j,hj,hsj⟩ := hj
  obtain ⟨p,hp,he⟩ := restrict_sum (wf_ofSimpleGraph G) hb hm s (weights G x)
  rw [← he,sum_range]
  have hv (k) (hk : k ∈ b.2.1) : k < n := List.mem_range.mp ((hb.1 b hm).2.2.1 hk)
  let S := univ.filter (fun k : Fin n => p k.val)
  have hn : S.Nonempty := ⟨⟨i,hv _ hi⟩,mem_filter.mpr ⟨mem_univ _,(hp i hi).mpr hsi⟩⟩
  have hs : S ≠ univ := by
    intro h
    have hm' : (⟨j,hv _ hj⟩ : Fin n) ∈ S := by rw [h]; exact mem_univ _
    exact hsj ((hp _ hj).mp (mem_filter.mp hm').2)
  apply le_trans (hx.cuts S hn hs)
  rw [← (labels G).cross hx]
  apply le_of_eq
  refine sum_congr rfl fun e _ => ?_
  rw [amount,MGraph.endsN_eq e.isLt,weights,dite_eq_left e.isLt]
  apply if_congr _ rfl rfl
  simp [S,labels,leftEnd,rightEnd]

end Poly.Block
