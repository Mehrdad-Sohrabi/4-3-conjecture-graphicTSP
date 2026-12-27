import Poly.WeaveCheck

namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}

noncomputable def matrix (G : SimpleGraph (Fin n)) (r : Row) :=
  tourMatrix n (combine (hostRows (graphInput G),r.1) r.2)

theorem as_total {K : Type} [Fintype K] (r : Row) (idx : K ≃ Fin r.2.length) :
    matrix G r = Assembly.total (fun k =>
      tourMatrix n (best (hostRows (graphInput G),r.1) (r.2.get (idx k)))) := by
  let c := (hostRows (graphInput G),r.1)
  let ys := r.2.map (best c)
  let e : K ≃ Fin ys.length := idx.trans (finCongr (by simp [ys]))
  have he (k) : ys.get (e k) = best c (r.2.get (idx k)) := by
    unfold ys
    rw [List.get_eq_getElem,List.getElem_map]
    rfl
  unfold matrix combine
  dsimp only
  rw [(hostRows_codes G).1,Block.Pieces.sum_eq _ e]
  exact congrArg Assembly.total (funext fun k => congrArg (tourMatrix n) (he k))

theorem actual_bits (t : Rows) :
    (ofSimpleGraph G).bits (extract (ofSimpleGraph G) t) =
      (ofSimpleGraph G).oddPart ((labels G).mult (tourMatrix n t)) := by
  funext e
  simp [MGraph.bits,extract,List.getD_eq_getElem?_getD,e.isLt]
  rfl

theorem emitted {r : Row} {ys : Masks} (hm : emit (graphInput G) r ∈ ys) :
    Supports G ys (matrix G r) := by
  refine ⟨_,hm,?_⟩
  rw [emit,mgraphOfInput_graphInput]
  exact actual_bits _

end Poly.Weave
