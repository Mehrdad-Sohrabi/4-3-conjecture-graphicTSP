import Poly.WeaveInputs
import Poly.SuppressTerminal

/-! # Using actual witnesses computed on terminal subgraphs

The local multigraph uses the original vertex numbers. Its vertices can
be sparse. Only the output matrix is padded to the ambient dimension.
-/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Poly.Coupling.Physical Gap.Labelled
variable {H : MGraph} {x : List ℕ} {σ : Type} {T : σ → ℕ → ℕ} {w : Witness σ}

def put (n : ℕ) (H : MGraph) (x : List ℕ) := mat ⟨List.range n,H.edges⟩ x

theorem put_time : ComputableInPolyTime (fun z : ℕ × MGraph × List ℕ => put z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encMGraph EL)) ER := by
  have ht : ComputableInPolyTime (fun z : ℕ × MGraph × List ℕ =>
      (⟨List.range z.1,z.2.1.edges⟩ : MGraph)) (encPair encUnary (encPair encMGraph EL)) encMGraph := by
    polytime
  exact mat_time.comp (ht.prod (snd _ _).snd')

structure Inside (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (H : MGraph) : Prop where
  wf : H.WF
  bound : ∀ i ∈ H.verts, i < n
  sites : elems n H.verts = S
  host : ∀ i j : Fin n, (i.val,j.val) ∈ H.edges → G.Adj i j

namespace Inside
variable (z : Inside G S H)

def a (e : H.Edge) : Fin n := ⟨(H.ends e).1,z.bound _ (z.wf.fst_mem e)⟩
def b (e : H.Edge) : Fin n := ⟨(H.ends e).2,z.bound _ (z.wf.snd_mem e)⟩

theorem physical (e : H.Edge) : G.Adj (z.a e) (z.b e) := z.host _ _ (H.edges.get_mem e)
include z in
theorem contains (i : Fin n) (hi : i.val ∈ H.verts) : i ∈ S := by rw [← z.sites];exact mem_elems.mpr hi
theorem mem_a (e : H.Edge) : z.a e ∈ S := z.contains _ (z.wf.fst_mem e)
theorem mem_b (e : H.Edge) : z.b e ∈ S := z.contains _ (z.wf.snd_mem e)

theorem written (x : List ℕ) :
    tourMatrix n (put n H x) = Labelled.matrix z.a z.b (H.mult x) := by
  funext i j
  change matrixEntry (put n H x) i.val j.val = _
  simp only [put,mat]
  simp [matrixEntry,i.isLt,j.isLt,-List.sum_map_add]
  rw [← List.sum_toFinset _ List.nodup_range]
  symm
  unfold Labelled.matrix
  refine sum_bij (fun (e : H.Edge) _ => e.val) ?_ ?_ ?_ ?_
  · intro e _; exact List.mem_toFinset.mpr (List.mem_range.mpr e.isLt)
  · intro e _ e' _ h; exact Fin.ext h
  · intro k hk
    exact ⟨⟨k,List.mem_range.mp (List.mem_toFinset.mp hk)⟩,mem_univ _,rfl⟩
  intro e _
  simp only [Fin.ext_iff,MGraph.mult,List.getD_eq_getElem?_getD]
  change _ = (if j.val = (H.endsN e.val).2 then if i.val = (H.endsN e.val).1
    then x[e.val]?.getD 0 else 0 else 0) + (if j.val = (H.endsN e.val).1 then
    if i.val = (H.endsN e.val).2 then x[e.val]?.getD 0 else 0 else 0)
  rw [H.endsN_eq e.isLt]
  rfl

include z

theorem write_cost (hw : Accept H T w) :
    Gap.length (tourMatrix n (put n H w.2)) = (w.2.sum : ℝ) := by
  rw [z.written,matrix_length,← Nat.cast_sum,← show H.size (H.mult w.2) = w.2.sum from hw.2.2.2]
  rfl

theorem write_degree (i : Fin n) :
    deg (tourMatrix n (put n H x)) i = H.degOf (H.mult x) i.val := by
  rw [z.written,matrix_degree _ _ _ (fun e => (z.physical e).ne),inc,sum_filter]
  simp only [MGraph.degOf,MGraph.Incident,Fin.ext_iff]
  rfl

theorem outside (i : Fin n) (hi : i ∉ S) :
    deg (tourMatrix n (put n H x)) i = 0 := by
  rw [z.written,matrix_degree _ _ _ (fun e => (z.physical e).ne),inc,sum_filter]
  exact sum_eq_zero fun e _ => ite_eq_right (not_or.mpr
    ⟨ne_of_mem_of_not_mem (z.mem_a e) hi,ne_of_mem_of_not_mem (z.mem_b e) hi⟩)

theorem constrained (i j : Fin n) (he : ¬ G.Adj i j) :
    tourMatrix n (put n H x) i j = 0 := by
  rw [z.written]
  unfold Labelled.matrix
  apply sum_eq_zero
  intro e _
  have hp := z.physical e
  have hp' := hp.symm
  split_ifs <;> grind

theorem connected (hc : H.ConnectedBy (fun e => 0 < H.mult x e))
    {U : Finset (Fin n)} (hu : U ⊆ S) (hne : U.Nonempty) (hn : U ≠ S) :
    ∃ i ∈ U, ∃ j ∉ U, 0 < tourMatrix n (put n H x) i j ∧ j ∈ S := by
  rw [z.written]
  by_contra! h
  let P := fun x : ℕ => ∃ i ∈ U, i.val = x
  have hp (i : Fin n) : P i.val ↔ i ∈ U := by simp [P,Fin.val_inj]
  have he (e : H.Edge) (hm : 0 < H.mult x e) :
      P (H.ends e).1 ↔ P (H.ends e).2 := by
    change P (z.a e).val ↔ P (z.b e).val
    rw [hp,hp]
    have hpos := matrix_uses z.a z.b (H.mult x) e hm
    exact ⟨fun ha => by_contra fun hb => h _ ha _ hb hpos (z.mem_b e),
      fun hb => by_contra fun ha => h _ hb _ ha (by rw [matrix_symm];exact hpos) (z.mem_a e)⟩
  obtain ⟨i,hi⟩ := hne
  have hs (j : Fin n) : j.val ∈ H.verts ↔ j ∈ S := by rw [← z.sites,mem_elems]
  apply hn
  refine Subset.antisymm hu ?_
  intro j hj
  exact (hp j).mp ((along P he (hc i.val ((hs i).mpr (hu hi)) j.val ((hs j).mpr hj))).mp
    ((hp i).mpr hi))

end Inside
end Poly.Weave
