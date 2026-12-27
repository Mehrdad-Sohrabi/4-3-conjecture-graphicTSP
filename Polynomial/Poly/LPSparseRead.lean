import Poly.LPSparse

namespace Poly.Face.Raw.Sparse
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Controller Adaptive
open Turing.MultiTapeTM ComputableInPolyTime

def findEntry (d : List (ℕ × ℕ)) (a : List ℕ) (i j : ℕ) : ℕ :=
  ((((d.zip a).filter fun r => r.1 == (i,j)).map Prod.snd).headD 0)

theorem find_time : ComputableInPolyTime
    (fun z : (List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => findEntry z.1.1 z.1.2 z.2.1 z.2.2)
    (encPair (encPair encDirs (encList encUnary)) (encPair encUnary encUnary)) encUnary := by
  unfold findEntry encDirs
  polytime

variable {n : ℕ} (i j : Fin n)

theorem read_absent (tail : List (Goal (Fin n))) (h : Goal.entry (i,j) ∉ tail)
    (answers : List ℕ) : read (.entry (i,j)) (tail.zip answers) = 0 := by
  induction tail generalizing answers with
  | nil => simp [read]
  | cons g gs ih =>
    simp only [List.mem_cons,not_or] at h
    cases answers <;> simp [read,h.1,ih h.2]

theorem read_find (D : List (Fin n × Fin n)) (tail : List (Goal (Fin n)))
    (h : Goal.entry (i,j) ∉ tail) (answers : List ℕ) :
    read (.entry (i,j)) (((D.map Goal.entry) ++ tail).zip answers) =
      findEntry (D.map down) answers i.val j.val := by
  induction D generalizing answers with
  | nil => simp [read_absent i j _ h,findEntry]
  | cons p ps ih =>
    obtain ⟨u,v⟩ := p
    cases answers with
    | nil => simp [read,findEntry]
    | cons a ans =>
      by_cases hu : i = u <;> by_cases hv : j = v <;>
        simp [read,findEntry,down,← Fin.ext_iff,hu,hv,Ne.symm,eq_comm (a:=u) (b:=i),
          eq_comm (a:=v) (b:=j)] <;> simpa [findEntry,hu,hv] using ih ans

theorem recover_eq (D : List (Fin n × Fin n)) (answers : List ℕ) :
    recover D answers i j =
      (findEntry (D.map down).reverse answers i.val j.val : ℚ) / 2 := by
  simp only [recover,decode,stages,List.reverse_cons,List.reverse_append,List.append_assoc,
    List.cons_append,List.nil_append,← List.map_reverse]
  rw [read_find]
  simp

end Poly.Face.Raw.Sparse
