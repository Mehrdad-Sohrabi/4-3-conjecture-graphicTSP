import Poly.LPRawOrder

namespace Poly.Face.Raw
open GraphicTSP Cslib.Complexity Controller Adaptive
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n)

theorem weightRows_eq (i j : Fin n) :
    weightRows (ofSimpleGraph G) i.val j.val =
    enum (Index.fin 3) (fun k => flowRow (flowMatrix G s (.inl ((i,j),k)))) := by
  simp [weightRows,enum_three,flowRow,flowMatrix,flow_coeff,flow,pairs,triples,
    E,fin_many,fin_each,coord,weight,← Fin.ext_iff,adj_iff,card_ofSimpleGraph]

theorem arcRows_eq (t i j : Fin n) :
    arcRows n t.val i.val j.val =
    enum (Index.fin 3) (fun k => flowRow (flowMatrix G s (.inr (.inl ((t,i,j),k))))) := by
  simp [arcRows,enum_three,flowRow,flowMatrix,flow_coeff,flow,pairs,triples,
    E,F,fin_many,fin_each,coord,weight,arc,← Fin.ext_iff]

theorem balance_eq (hs : s.val = 0) (t i : Fin n) (b : Bool) :
    balance n t.val i.val b = flowRow (flowMatrix G s (.inr (.inr ((t,i),b)))) := by
  by_cases h : i = t <;> cases b <;> 
    simp [balance,flowRow,flowMatrix,h,flow_coeff,flow,pairs,triples,L,
      net,fin_many,fin_each,← Fin.ext_iff,show i.val = 0 ↔ i = s by rw [Fin.ext_iff,hs]]

theorem initial_eq (hs : s.val = 0) :
    initData (ofSimpleGraph G) = objectiveData (v n) G s := by
  change _ = (((v n).cells.size,enum (v n).rules (fun r => flowRow (flowMatrix G s r))),
    coeffs (v n).cells.atIndex flowObjective)
  simp only [initData,card_ofSimpleGraph,Index.rules,sum_enum,pair_enum,pair_collect,
    enum_bit,← weightRows_eq,← arcRows_eq,← balance_eq G s hs,
    flow_coeff,pairs,triples,fin_each,fin_many]
  rfl

end Poly.Face.Raw
