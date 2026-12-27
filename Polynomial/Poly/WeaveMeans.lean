import Poly.WeaveTables

namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Poly.Coupling.Physical Gap.Labelled
variable {H : MGraph} {x : List ℕ} {σ : Type} {T : σ → ℕ → ℕ} {w : Witness σ}
variable {I : Type} [Fintype I] {weight : I → ℝ} {u : Station} {r : I → Common}

theorem states_mean [Fintype σ] [DecidableEq σ] (state : I → σ) (w : I → ℝ)
    (f : σ → ℝ) :
    ∑ i, w i * f (state i) =
      ∑ a : σ, (∑ i, if state i = a then w i else 0) * f a := by
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem two_mean (state : I → Bool) (hw : ∑ i, weight i = 1)
    (ht : (∑ i, if state i then weight i else 0) = 2 / 3)
    {W : Bool → List ℕ}
    (hc : (W false).sum + 2*(W true).sum + 6 ≤ 4*H.card) :
    ∑ i, weight i * (3 * ((W (state i)).sum : ℝ)) ≤ 4*(H.card : ℝ) - 6 := by
  have hf : (∑ i, if state i = false then weight i else 0) = 1 / 3 := by
    have ha : (∑ i, if state i = false then weight i else 0) +
        (∑ i, if state i then weight i else 0) = 1 := by
      rw [← sum_add_distrib,← hw]
      exact sum_congr rfl (by intro i _;cases state i <;> simp)
    linarith
  rw [states_mean state weight (fun a => 3 * ((W a).sum : ℝ)),Fintype.sum_bool,hf,ht]
  have he : ((W false).sum : ℝ) + 2*(W true).sum + 6 ≤ 4*(H.card : ℝ) := by exact_mod_cast hc
  linarith

theorem three_mean (state : I → Fin 3)
    (ht : ∀ a, (∑ i, if state i = a then weight i else 0) = 1 / 3)
    {W : Fin 3 → List ℕ}
    (hc : (W 0).sum + (W 1).sum + (W 2).sum + 6 ≤ 4*H.card) :
    ∑ i, weight i * (3 * ((W (state i)).sum : ℝ)) ≤ 4*(H.card : ℝ) - 6 := by
  rw [states_mean state weight (fun a => 3 * ((W a).sum : ℝ))]
  simp only [ht,Fin.sum_univ_three]
  have he : ((W 0).sum : ℝ) + (W 1).sum + (W 2).sum + 6 ≤ 4*(H.card : ℝ) := by
    exact_mod_cast hc
  linarith

end Poly.Weave
