import Poly.ArcRunTrace
/-! # The non-backtracking walk recovers every rotation of a degree-two cycle -/
namespace Poly.ArcRun
open Poly.Trim Gap Gap.Slots Finset
open scoped Classical
variable {n m : ℕ} {G : SimpleGraph (Fin n)} {A : Rows} {f : Fin m ≃ Fin n}

theorem forward_read (h : Codes A G) (hd : ∀ i, (neigh G i).card = 2)
    {i j k : Fin n} (ha : G.Adj j i) (hb : G.Adj j k) (hne : i ≠ k) :
    forward A (i.val,j.val) = (j.val,k.val) := by
  have he : neigh G j = {i,k} := by
    apply Eq.symm
    exact eq_of_subset_of_card_le (insert_subset (mem_neigh.mpr ha)
      (singleton_subset_iff.mpr (mem_neigh.mpr hb))) (by rw [hd, card_pair hne])
  have hh : k.val ∈ nexts A (i.val,j.val) := List.mem_filter.mpr
    ⟨List.mem_range.mpr (by rw [h.1];exact k.isLt),(Bool.and_eq_true _ _).mpr
      ⟨List.contains_iff_mem.mpr ((h.2 _ _).mpr hb),bne_iff_ne.mpr (Fin.val_injective.ne hne.symm)⟩⟩
  have hhead : (nexts A (i.val,j.val)).headD 0 ∈ nexts A (i.val,j.val) := by
    cases hx : nexts A (i.val,j.val) with
    | nil => rw [hx] at hh; contradiction
    | cons x xs => exact List.mem_cons_self
  obtain ⟨hx,ht⟩ := List.mem_filter.mp hhead
  have hlt := List.mem_range.mp hx
  rw [h.1] at hlt
  let z : Fin n := ⟨_,hlt⟩
  have hz : z ∈ neigh G j := mem_neigh.mpr ((h.2 j z).mp
    (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp ht).1))
  rw [he,mem_insert,mem_singleton] at hz
  have hz' : z = k := hz.resolve_left fun hh =>
    bne_iff_ne.mp ((Bool.and_eq_true _ _).mp ht).2 (congrArg Fin.val hh)
  exact Prod.ext rfl (congrArg Fin.val hz')

theorem read_walk [NeZero m] (hm : 3 ≤ m) (h : Codes A G)
    (hd : ∀ i, (neigh G i).card = 2)
    (hf : ∀ i, G.Adj (f i) (f (finRotate _ i))) :
    ∃ a ∈ List.range A.length, ∃ b ∈ List.range A.length,
      ∀ i, (walk A a b).idxOf (f i).val = i.val := by
  let R := finRotate m
  let t : Fin m → D := fun i => ((f (R.symm i)).val,(f i).val)
  have ht (i) : forward A (t i) = t (R i) := by
    have ha := (hf (R.symm i)).symm
    change G.Adj (f (R (R.symm i))) _ at ha
    rw [R.apply_symm_apply] at ha
    have hn : R.symm i ≠ R i := by
      apply mt (congrArg Fin.val)
      simp only [R,Circle.prev_val,Circle.step_val]
      split_ifs <;> omega
    unfold t
    rw [R.symm_apply_apply]
    exact forward_read h hd ha (hf i) (f.injective.ne hn)
  have hi (i : ℕ) (hi : i < m) : (forward A)^[i] (t 0) = t ⟨i,hi⟩ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega),ht]
      apply congrArg t
      apply Fin.ext
      simp only [R,Circle.step_val]
      split <;> omega
  let L := walk A (t 0).1 (t 0).2
  have hlen : L.length = m := by
    have hcard := Fintype.card_congr f
    simp only [Fintype.card_fin] at hcard
    simp [L,walk,h.1,hcard]
  have hget (i : Fin m) : L[i.val]'(by rw [hlen];exact i.isLt) = (f i).val := by
    simp only [L,walk,List.getElem_map,List.getElem_range,move]
    change ((forward A)^[i.val] (t 0)).2 = _
    rw [hi i.val i.isLt]
  refine ⟨(t 0).1,List.mem_range.mpr (by rw [h.1];exact (f _).isLt),
    (t 0).2,List.mem_range.mpr (by rw [h.1];exact (f _).isLt),?_⟩
  intro i
  have hx : (f i).val ∈ L := (hget i) ▸ List.getElem_mem _
  have hj := List.idxOf_lt_length_of_mem hx
  let j : Fin m := ⟨L.idxOf (f i).val,hj.trans_eq hlen⟩
  have he : (f j).val = (f i).val := (hget j).symm.trans (List.getElem_idxOf hj)
  exact congrArg Fin.val (f.injective (Fin.ext he))

end Poly.ArcRun
