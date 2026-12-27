import Poly.SlimSolveForkResult
import Poly.ParityCriterion

/-! # The remaining obligation is confined to local blocks

The algorithm runs all branches without testing the precondition. It
uses the least valid length on each separate block. The auxiliary
generator can behave arbitrarily on all covered blocks.
-/
namespace Poly.Residual
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Input GraphicTSP.Search
open Turing.MultiTapeTM ComputableInPolyTime Poly.Block Poly.Block.Matrix Poly.Repair
open Poly.Slim

def Covered (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  Near.Eligible k G ∨ Fork.Eligible G

def Remaining (k : ℕ) (f : Generator) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, Gap.TwoConnected G → 4 ≤ n →
    ¬ Covered k G →
    ∀ C : Gap.Cover G, ∀ d, Trim.Recorded d C → Bounds C (f (graphInput G,d))

def both (k : ℕ) (f : Generator) : Enumerate := fun p =>
  Near.convert k p.1 :: Fork.rows p.1 :: solver f p

variable {k : ℕ} {f : Generator} {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry}

theorem both_time (k : ℕ) (hf : ComputableInPolyTime f encInstance encMasks) :
    ComputableInPolyTime (both k f) encInstance encTables :=
  cons' ((Near.convert_time k).comp (fst _ _)) (cons' (Fork.rows_time.comp (fst _ _)) (solver_time hf))

theorem outputs (k : ℕ) (f : Generator) (hn : 4 ≤ n) (hc : G.Connected)
    (d : Trim.Record) :
    ∀ t ∈ both k f (graphInput G,d), Gap.Tour G (tourMatrix n t) := by
  have ht : 2 ≤ n := by omega
  simp only [both,solver,mgraphOfInput_graphInput,List.mem_cons,List.not_mem_nil,or_false]
  rintro t (rfl|rfl|rfl)
  · rw [Near.convert,mgraphOfInput_graphInput,mat_eq]
    apply unpack_tour
    rw [Near.select,mgraphOfInput_graphInput]
    exact (pick_spec (wf_ofSimpleGraph G) (isSimpleConn_ofSimpleGraph ht hc).2.1 _).1
  · rw [Fork.rows,mgraphOfInput_graphInput,mat_eq]
    apply unpack_tour
    rw [Fork.choice,mgraphOfInput_graphInput]
    exact (pick_spec (wf_ofSimpleGraph G) (isSimpleConn_ofSimpleGraph ht hc).2.1 _).1
  exact (dominates ht hc _).1

theorem best_of_blocks (L : Chart G b)
    (h : Covered k L.labelled ∨ (∀ C : Gap.Cover L.labelled,
      Trim.Recorded (localCover (ofSimpleGraph G,b)) C →
      Bounds C (f (graphInput L.labelled,localCover (ofSimpleGraph G,b)))))
    (hs : ((ofSimpleGraph G).sub b.2.1 b.2.2).Nonsep) (hn : 4 ≤ b.2.1.length)
    {w : ℕ → ℝ} (hw : LocalLP (ofSimpleGraph G) b w) :
    Good (ofSimpleGraph G) b (Matrix.select (both k f) (ofSimpleGraph G,b)) w := by
  let H := ofSimpleGraph G
  let d := localCover (H,b)
  let xs := both k f (graphInput L.labelled,d)
  let W := fun t => globalWrite ((H,b),t)
  have hg := L.two hs hn
  have hc := hg.connected (by simp; omega)
  have valid := outputs k f hn hc d
  have bargain : ∃ m ∈ xs,
      3 * Gap.length (tourMatrix b.2.1.length m) + 4 ≤ 4 * (b.2.2.map w).sum := by
    rcases h with he|he
    · rcases he with he|he
      · exact ⟨_,List.mem_cons_self,(Near.convert_spec hg hn he).2.trans
          (mul_le_mul_of_nonneg_left (L.lp_bound hw) (by norm_num))⟩
      exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,(Fork.rows_spec hg hn he).2.trans
        (mul_le_mul_of_nonneg_left (L.lp_bound hw) (by norm_num))⟩
    obtain ⟨C,hC,hcost⟩ := localCover_spec L hs hn
    have ht := bound_for_best (by omega) hc (he C hC)
    refine ⟨mat (ofSimpleGraph L.labelled) (decideBest (ofSimpleGraph L.labelled) (f (graphInput L.labelled,d))),?_,?_⟩
    · simp [xs,both,solver,mgraphOfInput_graphInput]
    have ha := ht.2
    linarith [hcost w hw]
  obtain ⟨m,hm,hprice⟩ := bargain
  have heq : Matrix.choices (both k f) (H,b) = xs.map W := by
    unfold Matrix.choices pack collect
    dsimp only
    rw [L.relabel_eq]
  obtain ⟨l,hl⟩ := exists_argminBy (l:=xs.map W) (key:=List.sum)
    (List.ne_nil_of_mem (List.mem_map.mpr ⟨_,hm,rfl⟩))
  have he : Matrix.select (both k f) (H,b) = l := by
    rw [Matrix.select,ite_eq_right (not_lt.mpr hn),heq,firstBest,hl]; rfl
  rw [he]
  obtain ⟨t,hmem,rfl⟩ := List.mem_map.mp (argminBy_mem hl)
  refine ⟨(L.write_spec (valid t hmem)).1,?_⟩
  have hu : (W t).sum ≤ (W m).sum := argminBy_le hl (List.mem_map.mpr ⟨_,hm,rfl⟩)
  have hh : (H.size (H.mult (W t)) : ℝ) ≤ Gap.length (tourMatrix b.2.1.length m) := by
    rw [← (L.write_spec (valid m hm)).2]
    exact Nat.cast_le.mpr ((write_sum (H,b) t).trans_le
      (hu.trans_eq (write_sum (H,b) m).symm))
  rw [InBudget,save,ite_eq_left hn]
  exact (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3)) (le_refl 4)).trans hprice

theorem best (h : Remaining k f) (L : Chart G b)
    (hs : ((ofSimpleGraph G).sub b.2.1 b.2.2).Nonsep) (hn : 4 ≤ b.2.1.length)
    {w : ℕ → ℝ} (hw : LocalLP (ofSimpleGraph G) b w) :
    Good (ofSimpleGraph G) b (Matrix.select (both k f) (ofSimpleGraph G,b)) w := by
  apply best_of_blocks L _ hs hn hw
  by_cases hh : Covered k L.labelled
  · exact .inl hh
  exact .inr fun C hc => h (L.two hs hn) hn hh C _ hc

theorem reduction (hf : ComputableInPolyTime f encInstance encMasks) (h : Remaining k f) :
    Solves (tour (Matrix.select (both k f))) := by
  refine ⟨tour_machine (Matrix.select_time (both_time k hf)),?_⟩
  intro n G hn hc
  apply batch_bound _ hn hc
  intro b hm w hw
  have hr : 0 ∈ (ofSimpleGraph G).verts := List.mem_range.mpr (by omega : 0 < n)
  have hb := isBlocksAlg_blocks.2 _ _ (wf_ofSimpleGraph G)
    (isSimpleConn_ofSimpleGraph (by omega) hc).2.1 hr
  have L := chart hb hm
  by_cases hl : b.2.1.length < 4
  · rw [Matrix.select,ite_eq_left hl]
    exact bounded_entry blockBound hb hm (small L hl) hw
  exact best h L (hb.1 b hm).2.2.2.2.2 (le_of_not_gt hl) hw

end Poly.Residual
