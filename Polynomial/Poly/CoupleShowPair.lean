import Poly.CoupleShow

/-! # The splice operation has exactly the displayed edge multiset -/
namespace Poly.Coupling.Source
open GraphicTSP Stack Stack.Bits Finset Cut

variable {G : MGraph} {x y : List Bool} {S : Ids} {b : Bool} {i j : ℕ}

theorem show_union (hw : G.WF) (hl : x.length = (child G S true).edges.length)
    (hz : hits G S x = []) (y : List Bool) :
    Display G (blend G S x y) ((shore hw S true x).union (shore hw S false y))
      (combined G S) := by
  apply show_both
  intro f hf
  rw [marks_parent hl y f hf,join_hits,hz,← total_shore hw,← total_shore hw]
  simp [total,Multi.union,Fintype.sum_sum_type,combined]

theorem show_glue (hw : G.WF) (hl : x.length = (child G S true).edges.length)
    (hi : i ∈ cuts G S) (hj : j ∈ cuts G S) (hz : hits G S x = [i,j]) (y : List Bool) :
    Display G (blend G S x y)
      ((shore hw S true x).glue (shore hw S false y)
        (terminalSite hw true hi) (terminalSite hw true hj)
        (terminalSite hw false hi) (terminalSite hw false hj)) (combined G S) := by
  apply show_both
  intro f hf
  rw [marks_parent hl y f hf,join_hits,hz,← total_shore hw,← total_shore hw]
  simp [total,Multi.glue,Multi.add,Multi.union,Fintype.sum_option,Fintype.sum_sum_type,
    combined,terminalSite,add_assoc]

noncomputable def components (G : MGraph) (x : List Bool) := G.numClasses (G.bits x)

theorem splice_off (h : Kernel G) (hs : Split G S) (hp : pair G S)
    (hx : Regular (child G S true) x) (hy : Regular (child G S false) y)
    (ha : bit 0 x = false) (hb : bit 0 y = false)
    (hl : x.length = (child G S true).edges.length) :
    Regular G (blend G S x y) ∧
      components G (blend G S x y) =
        components (child G S true) x + components (child G S false) y := by
  have hu := show_off h.wf hp ha true
  have hv := show_off h.wf hp hb false
  have hw := show_union h.wf hl (by simp [hits_pair hp,ha]) y
  have ht := child_wf h hs true
  have hf := child_wf h hs false
  unfold components
  rw [hw.factor h.wf,hw.count h.wf,hu.count ht,hv.count hf]
  exact Multi.two_inactive ((hu.factor ht).mp hx) ((hv.factor hf).mp hy)

theorem splice_on (h : Kernel G) (hs : Split G S) (hp : pair G S)
    (hx : Regular (child G S true) x) (hy : Regular (child G S false) y)
    (ha : bit 0 x = true) (hb : bit 0 y = true)
    (hl : x.length = (child G S true).edges.length) :
    Regular G (blend G S x y) ∧
      components G (blend G S x y) + 1 =
        components (child G S true) x + components (child G S false) y := by
  obtain ⟨i,j,hc⟩ := List.length_eq_two.mp (show (cuts G S).length = 2 from beq_iff_eq.mp hp)
  have hi : i ∈ cuts G S := by simp [hc]
  have hj : j ∈ cuts G S := by simp [hc]
  have hu := show_on h.wf hp ha true hi hj hc
  have hv := show_on h.wf hp hb false hi hj hc
  have hw := show_glue h.wf hl hi hj (by simp [hits_pair hp,ha,hc]) y
  have ht := child_wf h hs true
  have hf := child_wf h hs false
  unfold components
  rw [hw.factor h.wf,hw.count h.wf,hu.count ht,hv.count hf]
  exact Multi.two_active ((hu.factor ht).mp hx) ((hv.factor hf).mp hy)

theorem splice_three (h : Kernel G) (hs : Split G S) (hp : ¬ pair G S)
    (hx : Regular (child G S true) x) (hy : Regular (child G S false) y)
    (he : Bits.read (wire G S).1.2 x = Bits.read (wire G S).2 y)
    (ha : Bits.read (List.range (front G S)) x = pairBits (omission (0,1) x))
    (hl : x.length = (child G S true).edges.length) :
    Regular G (blend G S x y) ∧
      components G (blend G S x y) + 1 =
        components (child G S true) x + components (child G S false) y := by
  obtain ⟨i,j,hc⟩ := List.length_eq_two.mp (hits_size hs hp ha)
  have hi : i ∈ cuts G S := (List.mem_filter.mp
    (show i ∈ hits G S x from by simp [hc])).1
  have hj : j ∈ cuts G S := (List.mem_filter.mp
    (show j ∈ hits G S x from by simp [hc])).1
  have hu := show_two h.wf hs hp true hi hj hc
  have hv := show_two h.wf hs hp false hi hj ((hits_eq he).symm.trans hc)
  have hw := show_glue h.wf hl hi hj hc y
  have ht := child_wf h hs true
  have hf := child_wf h hs false
  unfold components
  rw [hw.factor h.wf,hw.count h.wf,hu.count ht,hv.count hf]
  exact Multi.three_active ((hu.factor ht).mp hx) ((hv.factor hf).mp hy)

end Poly.Coupling.Source
