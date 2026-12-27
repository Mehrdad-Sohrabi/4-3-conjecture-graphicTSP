import Poly.RelabelMatrix

/-! # The list route in section 5

This alternative to the signed shortcut only needs a mean bound. The local
routine outputs a list of integer matrices. Neither real weights nor the
indices of the averaging argument are inputs to the machine.
-/
namespace Poly.Block.Matrix
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Input GraphicTSP.Search
open Turing.MultiTapeTM ComputableInPolyTime Finset

abbrev Enumerate := Instance → List Trim.Rows
abbrev encTables := encList Trim.ER

def choices (f : Enumerate) (p : Call) : Menu :=
  (f (pack (collect p))).map (fun t => globalWrite (p,t))

def firstBest (xs : Menu) : List ℕ := (argminBy List.sum xs).getD []

def select (f : Enumerate) (p : Call) :=
  if p.2.2.1.length < 4 then exactBlock 9 p else firstBest (choices f p)

variable {f : Enumerate}

theorem select_time (hf : ComputableInPolyTime f encInstance encTables) :
    ComputableInPolyTime (select f) encCall (encList encUnary) := by
  have ht : ComputableInPolyTime (choices f) encCall encMenu :=
    mapWithInput (f:=fun p t => globalWrite (p,t))
      (hf.comp (pack_time.comp collect_time)) globalWrite_time
  have hk : ComputableInPolyTime (fun p : Call × List ℕ => p.2.sum)
      (encPair encCall (encList encUnary)) encUnary :=
    GraphicTSP.Matching.sum' (snd _ _)
  have ha := argminBy' (key:=fun (_ : Call) => List.sum) ht hk unary_lt
  have hl : ComputableInPolyTime (fun p : Call => p.2.2.1.length) encCall encUnary := by
    unfold encCall encEntry
    polytime
  exact ComputableInPolyTime.ite_decide (unary_lt.comp (hl.prod (const 4)))
    (exact_time 9) (optionGetDWithInput ha (const []))

def MeanValid (f : Enumerate) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, Gap.TwoConnected G → 4 ≤ n →
    ∀ C : Gap.Cover G, ∀ d, Trim.Recorded d C →
      let ys := f (graphInput G,d)
      (∀ t ∈ ys, Gap.Tour G (tourMatrix n t)) ∧
      ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (m : I → Trim.Rows),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, m i ∈ ys) ∧
          ∑ i, p i * (3 * Gap.length (tourMatrix n (m i))) ≤
            4 * ((n:ℝ) - 1) + 2 * C.defect

theorem write_sum (p : Call) (t : Trim.Rows) :
    p.1.size (p.1.mult (globalWrite (p,t))) = (globalWrite (p,t)).sum := by
  have he : List.ofFn (p.1.mult (globalWrite (p,t))) = globalWrite (p,t) := by
    have h : (globalWrite (p,t)).length = p.1.edges.length := by simp [globalWrite]
    refine List.ext_getElem (by simp [h]) fun i _ hi => ?_
    rw [List.getElem_ofFn]
    simp [MGraph.mult,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  have heq := congrArg List.sum he
  rw [List.sum_ofFn] at heq
  exact heq

theorem local_mean {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry}
    (L : Chart G b) (h : MeanValid f)
    (hs : ((ofSimpleGraph G).sub b.2.1 b.2.2).Nonsep) (hn : 4 ≤ b.2.1.length)
    {w : ℕ → ℝ} (hw : LocalLP (ofSimpleGraph G) b w) :
    Good (ofSimpleGraph G) b (select f (ofSimpleGraph G,b)) w := by
  let H := ofSimpleGraph G
  let d := localCover (H,b)
  let xs := f (graphInput L.labelled,d)
  let W := fun t => globalWrite ((H,b),t)
  obtain ⟨C,hc,hcost⟩ := localCover_spec L hs hn
  obtain ⟨ht,I,inst,p,m,hp,h₁,hm,hcst⟩ := h (L.two hs hn) hn C d hc
  have heq : choices f (H,b) = xs.map W := by
    unfold choices pack collect
    dsimp only
    rw [L.relabel_eq]
  have hnI : Nonempty I := by
    by_contra! ha
    simp at h₁
  obtain ⟨i⟩ := hnI
  obtain ⟨l,hl⟩ := exists_argminBy (l:=xs.map W) (key:=List.sum)
    (List.ne_nil_of_mem (List.mem_map.mpr ⟨_,hm i,rfl⟩))
  have he : select f (H,b) = l := by
    rw [select,ite_eq_right (not_lt.mpr hn),heq,firstBest,hl]; rfl
  rw [he]
  obtain ⟨t,hmem,rfl⟩ := List.mem_map.mp (argminBy_mem hl)
  refine ⟨(L.write_spec (ht t hmem)).1,?_⟩
  let a := (H.size (H.mult (W t)) : ℝ)
  have hpw (j : I) : a ≤ Gap.length (tourMatrix b.2.1.length (m j)) := by
    have he := (L.write_spec (ht _ (hm j))).2
    have hu : (W t).sum ≤ (W (m j)).sum :=
      argminBy_le hl (List.mem_map.mpr ⟨_,hm j,rfl⟩)
    rw [← he]
    exact Nat.cast_le.mpr ((write_sum (H,b) t).trans_le
      (hu.trans_eq (write_sum (H,b) (m j)).symm))
  have ha := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hpw j) (by norm_num : (0:ℝ) ≤ 3)) (hp j)
  rw [← sum_mul,h₁,one_mul] at ha
  unfold InBudget
  rw [save,ite_eq_left hn]
  change 3*a + 4 ≤ _
  linarith [hcost w hw]

theorem list_reduction (hf : ComputableInPolyTime f encInstance encTables)
    (h : MeanValid f) : Solves (tour (select f)) := by
  refine ⟨tour_machine (select_time hf),?_⟩
  intro n G hn hc
  apply batch_bound _ hn hc
  intro b hm w hw
  have hr : 0 ∈ (ofSimpleGraph G).verts := List.mem_range.mpr (by omega : 0 < n)
  have hb := isBlocksAlg_blocks.2 _ _ (wf_ofSimpleGraph G)
    (isSimpleConn_ofSimpleGraph (by omega) hc).2.1 hr
  have L := chart hb hm
  by_cases hl : b.2.1.length < 4
  · rw [select,ite_eq_left hl]
    exact bounded_entry blockBound hb hm (small L hl) hw
  exact local_mean L h (hb.1 b hm).2.2.2.2.2 (le_of_not_gt hl) hw

end Poly.Block.Matrix

