import Poly.LPRawOrder

namespace Poly.Face.Raw
open GraphicTSP Cslib.Complexity Controller Adaptive
variable {n : ℕ}

theorem edgeTemplates_eq (i j : Fin n) :
    edgeTemplates n i.val j.val =
    enum (Index.fin 4) (fun k => template (v n) (.inl ((i,j),k))) := by
  simp [edgeTemplates,template,branch,guards,ident_eq,baseRow,profile,row_coeff,row,
    pairs,E,edge,empty,fin_many,fin_each,enum_four,← Fin.ext_iff]

theorem vertexTemplates_eq (i : Fin n) :
    vertexTemplates n i.val =
    enum (Index.fin 5) (fun k => template (v n) (.inr (.inl (i,k)))) := by
  simp [vertexTemplates,template,branch,guards,indices_eq,baseRow,profile,row_coeff,row,
    pairs,T,degree,epi,empty,fin_many,fin_each,enum_five,idx_eq,← Fin.ext_iff]

theorem triangle_eq (i j k : Fin n) :
    triangle n i.val j.val k.val =
    template (v n) (.inr (.inr (i,j,k))) := by
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k <;>
    simp [triangle,contact,template,branch,guards,indices_eq,baseRow,profile,row_coeff,row,
      pairs,E,edge,empty,fin_many,fin_each,← Fin.ext_iff,h]

theorem table_eq (n : ℕ) : table n = templates (v n) := by
  simp only [table,base_enum,baseLabels,sum_enum,pair_enum,pair_collect,fin_each,fin_many,
    edgeTemplates_eq,vertexTemplates_eq,triangle_eq]

end Poly.Face.Raw
