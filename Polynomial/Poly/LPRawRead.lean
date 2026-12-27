import Poly.LPRawSelection

/-! Locating the selected half-integral entries in the reversed scan log. -/
namespace Poly.Face.Raw
open Controller Adaptive
variable {V : Type} [DecidableEq V]

theorem read_zip (D : List (V × V)) (hD : D.Nodup) (tail : List (Goal V))
    (answers : List ℕ) (k : ℕ) (hk : k < D.length) :
    read (.entry D[k]) (((D.map Goal.entry) ++ tail).zip answers) =
      answers.getD k 0 := by
  induction D generalizing k answers with
  | nil => simp at hk
  | cons p ps ih =>
    obtain ⟨hp,hn⟩ := List.nodup_cons.mp hD
    cases answers with
    | nil => simp [read]
    | cons a ans =>
      cases k with
      | zero => simp [read]
      | succ k =>
        have hk' : k < ps.length := by simpa using hk
        have hne : ps[k] ≠ p := by
          intro he
          exact hp (he ▸ (List.getElem_mem hk' : ps[k] ∈ ps))
        simp [read,hne,ih hn ans k hk']

variable {n : ℕ}

theorem pairs_nodup (n : ℕ) : (allPairs n).reverse.Nodup := by
  rw [List.nodup_reverse]
  exact List.nodup_ofFn.mpr ((v n).pair (v n)).atIndex.injective

theorem ident_lt (i j : Fin n) : ident n i.val j.val < n*n :=
  (((v n).pair (v n)).atIndex.symm (i,j)).isLt

theorem pairs_get (i j : Fin n) (h : ident n i.val j.val < (allPairs n).length) :
    (allPairs n)[ident n i.val j.val] = (i,j) := by
  unfold allPairs enum at *
  rw [List.getElem_ofFn]
  exact ((v n).pair (v n)).atIndex.apply_symm_apply (i,j)

def address (n i j : ℕ) : ℕ := n*n - 1 - ident n i j

theorem recover_eq (answers : List ℕ) (i j : Fin n) :
    recover (allPairs n) answers i j =
    (answers.getD (address n i.val j.val) 0 : ℚ) / 2 := by
  have h := ident_lt i j
  have hk : address n i.val j.val < (allPairs n).reverse.length := by
    rw [List.length_reverse,length_allPairs,address]; omega
  have he : (allPairs n).reverse[address n i.val j.val] = (i,j) := by
    rw [List.getElem_reverse]
    have hr : (allPairs n).length - 1 - address n i.val j.val = ident n i.val j.val := by
      rw [length_allPairs,address]; omega
    simp only [hr]
    exact pairs_get i j _
  have hr := read_zip _ (pairs_nodup n)
    (((allPairs n).map Goal.zero).reverse ++ [.mass,.deviation]) answers _ hk
  rw [he] at hr
  simp only [recover,decode,stages,List.reverse_cons,List.reverse_append,List.append_assoc,
    List.cons_append,List.nil_append,← List.map_reverse] 
  rw [← List.map_reverse] at hr
  rw [hr]

end Poly.Face.Raw
