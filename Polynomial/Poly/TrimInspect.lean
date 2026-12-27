import Poly.TrimData
import Poly.TrimCover

/-! Compute the retained unit incidences and the centers and vertex sets of
exceptional components directly from the four lists of a cover. -/
namespace Poly.Trim
open Gap Gap.Slots Finset GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

def exceptAt (U F : Rows) (i : ℕ) :=
  let ns := neighbors (List.range U.length) U i
  ns.length == 3 && ns.all fun j => ns.all fun k => j == k || (row F j).contains k

def exc (U F : Rows) := (List.range U.length).filter (exceptAt U F)

def lost (U F : Rows) :=
  (List.range U.length).filter fun i => (exc U F).any fun j => i == j || (row U j).contains i

def retained (n : ℕ) (m : Rows) :=
  (List.range n).map fun i =>
    (List.range n).filter fun j => (row m i).contains j && (row m j).contains i

def inspect (p : Output) :=
  let U := p.1.1.1
  let F := p.1.1.2
  (retained U.length p.2,exc U F,lost U F)

abbrev EInfo := encPair ER (encPair EL EL)

theorem inspect_time : ComputableInPolyTime inspect EO EInfo := by
  unfold inspect retained lost exc exceptAt EO EI EP EInfo ER EL
  dsimp only
  fun_prop

variable {n : ℕ} {U F : SimpleGraph (Fin n)} {A B : Rows}

theorem retained_eq (m : Rows) : marks n (retained n m) = kept (marks n m) := by
  ext i j
  simp [retained,row_range]

theorem exceptAt_iff (hu : Codes A U) (hf : Codes B F) (i : Fin n) :
    exceptAt A B i.val = true ↔ Exception U F i := by
  simp only [exceptAt,hu.1,Bool.and_eq_true,beq_iff_eq,neighbors_card,hu.eq,
    List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem,Exception]
  refine and_congr_right fun _ => ?_
  have eq (j : Fin n) :
      j.val ∈ neighbors (List.range n) A i.val ↔ j ∈ neigh U i := by
    rw [← hu.eq,← neighbors_eq]; simp
  constructor
  · intro h j hj k hk hne
    exact (hf.2 j k).mp ((h _ ((eq j).mpr hj) _ ((eq k).mpr hk)).resolve_left
      (Fin.val_ne_of_ne hne))
  intro h j hj k hk
  let u : Fin n := ⟨j,List.mem_range.mp (List.mem_filter.mp hj).1⟩
  let v : Fin n := ⟨k,List.mem_range.mp (List.mem_filter.mp hk).1⟩
  exact or_iff_not_imp_left.mpr fun hne =>
    (hf.2 u v).mpr (h u ((eq u).mp hj) v ((eq v).mp hk) fun e => hne (congrArg Fin.val e))

theorem exc_eq (hu : Codes A U) (hf : Codes B F) :
    elems n (exc A B) = centers U F := by
  ext i
  simp [exc,hu.1,exceptAt_iff hu hf,centers]

theorem lost_eq (hu : Codes A U) (hf : Codes B F) :
    elems n (lost A B) = removed U F := by
  ext i
  simp only [lost,mem_elems,List.mem_filter,hu.1,List.mem_range,i.isLt,true_and,
    List.any_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,removed,mem_filter,mem_univ]
  constructor
  · rintro ⟨j,hj,h⟩
    let v : Fin n := ⟨j,by rw [← hu.1]; exact List.mem_range.mp (List.mem_filter.mp hj).1⟩
    have hv : v ∈ centers U F := (exc_eq hu hf) ▸ (mem_elems.mpr hj : v ∈ elems n (exc A B))
    simp only [centers,mem_filter,mem_univ,true_and] at hv
    exact ⟨v,hv,h.imp Fin.ext (hu.2 v i).mp⟩
  rintro ⟨v,hv,h⟩
  exact ⟨v.val,List.mem_filter.mpr ⟨List.mem_range.mpr (by rw [hu.1]; exact v.isLt),
    (exceptAt_iff hu hf v).mpr hv⟩,h.imp (congrArg Fin.val) (hu.2 v i).mpr⟩

end Poly.Trim
