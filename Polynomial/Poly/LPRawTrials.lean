import Poly.LPRawOrder

namespace Poly.Face.Raw
open GraphicTSP Cslib.Complexity Controller Adaptive
variable {n : ℕ}

def allPairs (n : ℕ) : List (Fin n × Fin n) := enum ((v n).pair (v n)) id

theorem length_allPairs (n : ℕ) : (allPairs n).length = n*n := by
  simp [allPairs,enum]
  rfl

theorem enumerates (G : SimpleGraph (Fin n)) : Enumerates G (allPairs n) := by
  intro i j _
  obtain ⟨k,hk⟩ := ((v n).pair (v n)).atIndex.surjective (i,j)
  apply List.mem_ofFn.mpr
  exact ⟨k,hk⟩

theorem trial_zero_eq (i j : Fin n) (k : ℕ) :
    trial (v n) (.zero (i,j),k) =
      (k,if k = 0 then row n (E i.val j.val) (fun _ => 0) 0 else empty n) := by
  by_cases h : k = 0 <;> simp [trial,extraRow,h,row_coeff,row,pairs,empty,edge,E,
    fin_many,fin_each,← Fin.ext_iff]

theorem noUse_eq (i j : Fin n) (M : ℕ) :
    batch (v n) M (.zero (i,j)) = noUse n i.val j.val := by
  simp only [batch,cap,trial_zero_eq,noUse,trials,each,ite_true]

theorem takeEntry_eq (i j : Fin n) (M : ℕ) :
    batch (v n) M (.entry (i,j)) = takeEntry n i.val j.val := by
  simp [batch,trial,cap,takeEntry,trials,extraRow,row_coeff,row,pairs,edge,E,
    fin_many,fin_each,← Fin.ext_iff]
  rfl

theorem map_range (n : ℕ) {A : Type} (f : ℕ → A) : (List.range n).map f =
    enum (Index.fin n) (fun i => f i.val) := fin_each n f

theorem penalty_eq (M : ℕ) :
    batch (v n) M .deviation = trials M (fun k => row n (fun _ _ => 0) (fun _ => 1) k) := by
  simp only [batch,trial,cap,trials,extraRow,row_coeff,row,pairs,fin_many,fin_each,map_range]
  rfl

theorem mass_eq (M : ℕ) :
    batch (v n) M .mass = trials M (fun k => row n (fun _ _ => 1) (fun _ => 0) k) := by
  simp only [batch,trial,cap,trials,extraRow,row_coeff,row,pairs,fin_many,fin_each,map_range]
  rfl

theorem options_eq (n : ℕ) : options n =
    (stages (allPairs n)).map (batch (v n) (limit (v n).size (allPairs n))) := by
  simp only [limit,idx_eq,length_allPairs]
  simp only [stages,List.map_cons,List.map_append,List.map_map,
    penalty_eq,mass_eq]
  simp only [allPairs,← enum_map]
  simp only [pair_enum,Function.comp_def,noUse_eq,takeEntry_eq]
  simp only [options,fin_many,fin_each]

end Poly.Face.Raw
