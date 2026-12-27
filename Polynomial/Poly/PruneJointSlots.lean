import Poly.PruneJointSpec

/-! # Edge positions and incidence requests in the reduced graph -/
namespace Poly.Outer.Pruned
open GraphicTSP Finset
open scoped Classical

variable {V F : Type} {a b : F → V} {G : MGraph} (d : Encoding a b G) (D : List ℕ)

lemma keep_mem (e : Live d D) : (d.idx e.val).val ∈ keep G D := by
  simp [keep,indices,(d.idx e.val).isLt,e.property]

lemma shrink_length : (shrink G D).edges.length = (keep G D).length := by simp [shrink]

def slot (e : Live d D) : (shrink G D).Edge :=
  ⟨(keep G D).idxOf (d.idx e.val).val,
    (List.idxOf_lt_length_of_mem (keep_mem d D e)).trans_eq (shrink_length D).symm⟩

lemma slot_read (e : Live d D) :
    (keep G D).getD (slot d D e).val 0 = (d.idx e.val).val := by
  have hu := List.idxOf_lt_length_of_mem (keep_mem d D e)
  simp only [slot,List.getD_eq_getElem _ _ hu,List.getElem_idxOf hu]

lemma slot_inj : Function.Injective (slot d D) := by
  intro e f h
  apply Subtype.ext
  apply d.idx.injective
  apply Fin.ext
  rw [← slot_read d D,← slot_read d D,h]

lemma slot_surj : Function.Surjective (slot d D) := by
  intro i
  have hi := i.isLt.trans_eq (shrink_length D)
  have hm : (keep G D)[i.val] < G.edges.length ∧ (keep G D)[i.val] ∉ D := by
    have hh := List.mem_filter.mp (List.getElem_mem hi)
    exact ⟨List.mem_range.mp hh.1,fun h => by simpa [h] using hh.2⟩
  let x : G.Edge := ⟨_,hm.1⟩
  have he : (d.idx (d.idx.symm x)).val ∉ D := by rw [Equiv.apply_symm_apply];exact hm.2
  refine ⟨⟨_,he⟩,Fin.ext ?_⟩
  change (keep G D).idxOf (d.idx (d.idx.symm x)).val = _
  have hn : (keep G D).Nodup := List.nodup_range.filter _
  rw [Equiv.apply_symm_apply]
  exact hn.idxOf_getElem i.val hi

lemma ends (e : Live d D) :
    (shrink G D).ends (slot d D e) = (d.name (a e.val),d.name (b e.val)) := by
  rw [← d.ends]
  have hi := (slot d D e).isLt.trans_eq (shrink_length D)
  have hh := slot_read d D e
  rw [List.getD_eq_getElem _ _ hi] at hh
  change ((keep G D).map G.endsN)[(slot d D e).val]'(by simpa using hi) = _
  rw [List.getElem_map,hh]
  exact List.getD_eq_get _ _ (d.idx e.val)

noncomputable def encoding :
    Encoding (fun e : Live d D => a e.val) (fun e => b e.val) (shrink G D) where
  name := d.name
  idx := Equiv.ofBijective (slot d D) ⟨slot_inj d D,slot_surj d D⟩
  nodup := d.nodup
  vertices := d.vertices
  ends := ends d D

lemma adjust_read (R : Table) (i : ℕ) :
    (adjust G D R).getD i [] = (R.getD i []).map (keep G D).idxOf := by
  by_cases hi : i < R.length
  · rw [List.getD_eq_getElem _ _ (by simpa [adjust] using hi),List.getD_eq_getElem _ _ hi]
    exact List.getElem_map ..
  rw [List.getD_eq_default _ _ (by simpa [adjust] using le_of_not_gt hi),
    List.getD_eq_default _ _ (le_of_not_gt hi)]
  rfl

variable [Fintype F] [DecidableEq F] {d D} {R : Table} {Q : V → Finset F}

theorem requests (h : Requests d R Q) (ha : ∀ v, ∀ e ∈ Q v, (d.idx e).val ∉ D) :
    Requests (encoding d D) (adjust G D R) (restrict d D Q) := by
  constructor
  intro v i
  change i ∈ (adjust G D R).getD (d.name v) [] ↔ _
  rw [adjust_read,List.mem_map]
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨e,he,rfl⟩ := (h.mem v k).mp hk
    exact ⟨⟨e,ha v e he⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  rintro ⟨e,he,rfl⟩
  exact ⟨_,(h.mem v _).mpr ⟨e.val,(mem_filter.mp he).2,rfl⟩,rfl⟩

end Poly.Outer.Pruned
