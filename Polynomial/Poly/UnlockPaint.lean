import Poly.UnlockBlend

/-! # Writing the spliced state in the original numbering -/
namespace Poly.Unlock.Seam
open GraphicTSP Poly.Trim Poly.Block Poly.Repair
open Gap Gap.Slots Gap.Replacement Sum Finset
open scoped Classical
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {f : Fin n ≃ V} {S : Finset V} {O I : List ℕ}
    (o : Located f Sᶜ O) (i : Located f S I)

noncomputable def bind : Fin O.length ⊕ Fin I.length ≃ V :=
  let c : ↥(Sᶜ) ≃ {v : V // v ∉ S} := Equiv.subtypeEquivRight fun _ => mem_compl
  (Equiv.sumCongr (o.chart.trans c) i.chart).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ S)))

lemma bind_out (x : Fin O.length) : bind o i (inl x) = (o.chart x).val := rfl
lemma bind_in (x : Fin I.length) : bind o i (inr x) = (i.chart x).val := rfl

lemma ix {l : List ℕ} (h : Located f S l) (x : Fin l.length) :
    l.idxOf (coords f (h.chart x).val) = x.val := by
  rw [h.index,h.chart.symm_apply_apply]

lemma read_paint {d : ℕ} (F : ℕ → ℕ → ℕ) (x y : ℕ) (hx : x < d) (hy : y < d) :
    matrixEntry (fill d F) x y = F x y := by simp [matrixEntry,fill,hx,hy]

lemma expand_eq (a b : Fin O.length) (u v : Fin I.length) (X : SimpleGraph (Fin O.length))
    (B : Trim.Pair) (z : Order.Row) :
    back f (expand ((((O,I),(a.val,b.val),u.val,v.val),ofSimpleGraph X),B) z) =
      transport (bind o i) (linked X a b u v B z) := by
  have hlen : O.length + I.length = n := by
    simpa using Fintype.card_congr ((bind o i).trans f.symm)
  have hlt (x : V) : coords f x < O.length + I.length := by
    rw [hlen];exact (f.symm x).isLt
  have ho (x : Fin O.length) : O.contains (coords f (o.chart x).val) = true :=
    List.contains_iff_mem.mpr ((o.match' _).mpr (o.chart x).property)
  have hi (x : Fin I.length) : O.contains (coords f (i.chart x).val) ≠ true := by
    rw [ne_eq,List.contains_iff_mem,o.match',mem_compl]
    exact not_not.mpr (i.chart x).property
  funext r s
  obtain ⟨x,rfl⟩ := (bind o i).surjective r
  obtain ⟨y,rfl⟩ := (bind o i).surjective s
  have hc (x : V) : coords f x = (f.symm x).val := rfl
  simp only [back,expand,paint,tourMatrix,transport,Equiv.symm_apply_apply,← hc]
  rw [read_paint _ _ _ (hlt _) (hlt _)]
  cases x <;> cases y <;>
    simp only [bind_out,bind_in,ho,hi,Bool.false_eq_true,ite_true,ite_false,cutCross,ix,linked,splice,body,
      boundary,Fin.val_inj,tourMatrix,chooseState]
  split <;> rfl

end Poly.Unlock.Seam
