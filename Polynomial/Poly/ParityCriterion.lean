import Poly.ParityMin

namespace Poly.Repair
open GraphicTSP GraphicTSP.MGraph GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Poly.Block Poly.Block.Matrix Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Gap.Cover G} {f : Generator}

/-- Only edge parity is required from the computed list. The probability
weights, doubled edges, and even the identification of the good rows
may be entirely noncomputable. -/
def Bounds (C : Gap.Cover G) (ys : Masks) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (m : I → Fin n → Fin n → ℕ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, Gap.Tour G (m i)) ∧ (∀ i, Supports G ys (m i)) ∧
    ∑ i, w i * (3 * Gap.length (m i)) ≤ 4 * ((n:ℝ)-1) + 2 * C.defect

theorem bound_for_best (hn : 2 ≤ n) (hc : G.Connected) {ys : Masks}
    (h : Bounds C ys) :
    let H := ofSimpleGraph G
    let t := tourMatrix n (mat H (decideBest H ys))
    Gap.Tour G t ∧ 3 * Gap.length t ≤ 4 * ((n:ℝ)-1) + 2 * C.defect := by
  obtain ⟨I,inst,w,m,hw,hs,ht,hp,hcst⟩ := h
  obtain ⟨hb,hdom⟩ := dominates hn hc ys
  refine ⟨hb,?_⟩
  have hsum := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hdom (m i) (ht i) (hp i)) (by norm_num : (0:ℝ) ≤ 3)) (hw i)
  rw [← sum_mul,hs,one_mul] at hsum
  exact hsum.trans hcst

def Supplies (f : Generator) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, Gap.TwoConnected G → 4 ≤ n →
    ∀ C : Gap.Cover G, ∀ d, Trim.Recorded d C → Bounds C (f (graphInput G,d))

theorem mean_valid (h : Supplies f) : MeanValid (solver f) := by
  intro n G hg hn C d hd
  let H := ofSimpleGraph G
  let ys := f (graphInput G,d)
  let t := mat H (decideBest H ys)
  have he : solver f (graphInput G,d) = [t] := by simp [solver,t,H,ys,mgraphOfInput_graphInput]
  have hn' : 3 ≤ Fintype.card (Fin n) := by simp; omega
  obtain ⟨ht,hl⟩ := bound_for_best (by omega) (hg.connected hn') (h hg hn C d hd)
  simp only [he,List.mem_singleton]
  refine ⟨?_,Unit,inferInstance,fun _ => 1,fun _ => t,by simp,by simp,fun _ => rfl,?_⟩
  · intro s hs; rw [hs]; exact ht
  simpa using hl

theorem reduction (hf : ComputableInPolyTime f encInstance encMasks)
    (h : Supplies f) : Solves (tour (Matrix.select (solver f))) :=
  list_reduction (solver_time hf) (mean_valid h)

end Poly.Repair
