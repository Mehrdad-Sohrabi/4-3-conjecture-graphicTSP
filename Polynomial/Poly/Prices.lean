import GraphicTSP.Found.Spec
import Poly.Rational
namespace Poly.Affine
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
variable {G : MGraph}
def query (x : PriceInput) : JoinQuery := ⟨x.1,[],prices x,[]⟩

theorem query_time : ComputableInPolyTime query encPrice encJoinQuery := by
  have := prices_time
  unfold query encPrice
  polytime

def shifted (G : MGraph) (D : List ℕ) (w : G.Edge → ℚ) (e : G.Edge) : ℚ :=
  w e - ((∑ i, |w i|) + 1) * ((if (G.ends e).1 ∈ D.toFinset then 1 else 0) +
      (if (G.ends e).2 ∈ D.toFinset then 1 else 0))

theorem bonus_eq (w : G.Edge → ℚ) : bonus (List.ofFn w) = (∑ e, |w e|) + 1 := by
  have hm : mag = fun x => |x| := by
    funext x
    simp only [mag]
    split
    · exact (abs_of_neg (by assumption)).symm
    · exact (abs_of_nonneg (by linarith)).symm
  simp [bonus,List.map_ofFn,List.sum_ofFn,hm,Function.comp_def]

theorem prices_length (D : List ℕ) (w : G.Edge → ℚ) :
    (prices (G,D,List.ofFn w)).length = G.edges.length := by
  simp [prices]

theorem price_at (D : List ℕ) (w : G.Edge → ℚ) (e : G.Edge) :
    (prices (G,D,List.ofFn w)).getD e.val 0 = shifted G D w e := by
  have h : e.val < (prices (G,D,List.ofFn w)).length := by
    rw [prices_length]; exact e.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  simp [prices,List.getElem_zip,bonus_eq,shifted,changePrice,MGraph.ends]

theorem cost_eq (D : List ℕ) (w : G.Edge → ℚ) (J : G.Edge → Bool) :
    (query (G,D,List.ofFn w)).cost J = G.wsum (shifted G D w) J := by
  change (∑ e : G.Edge, if J e then (prices (G,D,List.ofFn w)).getD e.val 0 else 0) = _
  simp only [MGraph.wsum,price_at]

theorem feasible_iff (D : List ℕ) (w : G.Edge → ℚ) (J : G.Edge → Bool) :
    (query (G,D,List.ofFn w)).Feasible J ↔ G.IsEvenSet J := by
  simp only [query, JoinQuery.Feasible, MGraph.IsEvenSet,List.not_mem_nil,iff_false,
    false_implies,implies_true,and_true, Nat.even_iff]
  constructor <;> intro h v hv <;> specialize h v hv <;> omega

end Poly.Affine
