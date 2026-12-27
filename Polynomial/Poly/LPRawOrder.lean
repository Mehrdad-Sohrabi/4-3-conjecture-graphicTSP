import GraphicTSP.Found.Graph.Euler
import Poly.LPRaw

namespace Poly.Face.Raw
open GraphicTSP Cslib.Complexity Controller Adaptive
variable {n : ℕ} {A : Type}

theorem enum_three (f : Fin 3 → A) :
    enum (Index.fin 3) f = [f 0,f 1,f 2] := by
  unfold enum Index.fin
  simp only [List.ofFn_succ,List.ofFn_zero]
  rfl
theorem enum_four (f : Fin 4 → A) :
    enum (Index.fin 4) f = [f 0,f 1,f 2,f 3] := by
  unfold enum Index.fin
  simp only [List.ofFn_succ,List.ofFn_zero]
  rfl
theorem enum_five (f : Fin 5 → A) :
    enum (Index.fin 5) f = [f 0,f 1,f 2,f 3,f 4] := by
  unfold enum Index.fin
  simp only [List.ofFn_succ,List.ofFn_zero]
  rfl
theorem enum_bit (f : Bool → A) :
    enum Index.bit f = [f (finTwoEquiv 0),f (finTwoEquiv 1)] := by
  unfold enum Index.bit
  simp only [List.ofFn_succ,List.ofFn_zero]
  rfl

abbrev v (n : ℕ) := Index.fin n

def flowRow (r : FRow (Fin n)) : LinearInequality :=
  ⟨coeffs (v n).cells.atIndex r.1,r.2⟩

theorem flow_coeff (q : FVec (Fin n)) :
    coeffs (v n).cells.atIndex q =
      collect (v n) (fun i => enum (v n) (fun j => q (.inl (i,j)))) ++
      collect (v n) (fun t => collect (v n) (fun i =>
        enum (v n) (fun j => q (.inr (t,i,j))))) := by
  change enum (v n).cells q = _
  rw [Index.cells,sum_enum,pair_enum,pair_enum]
  simp only [pair_enum]

theorem row_coeff (q : Vec (Fin n)) :
    coeffs (v n).cols.atIndex q =
      collect (v n) (fun i => enum (v n) (fun j => q (.inl (i,j)))) ++
      enum (v n) (fun i => q (.inr i)) := by
  change enum (v n).cols q = _
  rw [Index.cols,sum_enum,pair_enum]

theorem adj_iff (G : SimpleGraph (Fin n)) (i j : Fin n) :
    adj (ofSimpleGraph G) i.val j.val = true ↔ G.Adj i j := by
  rw [← adj_ofSimpleGraph G,MGraph.adj_iff_mem]
  simp [adj]

theorem ident_eq (i j : Fin n) : indexOf (v n) i j = ident n i.val j.val := rfl

theorem indices_eq (i : Fin n) : indices (v n) i = each n (ident n i.val) := by
  rw [fin_each]; rfl

theorem base_enum :
    templates (v n) =
      enum (baseLabels (v n)) (template (v n)) := rfl

theorem idx_eq (n : ℕ) : (v n).size = n := rfl

end Poly.Face.Raw
