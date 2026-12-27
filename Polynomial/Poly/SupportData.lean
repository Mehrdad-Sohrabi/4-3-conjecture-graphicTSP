import Poly.SupportLabels
import Poly.Slim

/-! # Every support edge belongs to a tight shore in the labelled graph -/

namespace Poly.Support
open GraphicTSP Gap Finset Poly.Cut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {H : MGraph} {x : Fin n → Fin n → ℝ}

def restrict (n : ℕ) (A : Finset ℕ) := univ.filter fun i : Fin n => i.val ∈ A

@[simp] theorem restrict_mem (A : Finset ℕ) (i : Fin n) : i ∈ restrict n A ↔ i.val ∈ A := by
  simp [restrict]

theorem restrict_image (S : Finset (Fin n)) : restrict n (S.image Fin.val) = S := by
  ext i
  rw [restrict_mem,mem_image]
  exact ⟨fun ⟨j,hj,he⟩ => Fin.ext he ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem proper (hv : H.verts = List.range n) {A : Finset ℕ} (ha : Proper H A) :
    (restrict n A).Nonempty ∧ restrict n A ≠ univ := by
  obtain ⟨hs,⟨i,hi⟩,j,hj,hj'⟩ := ha
  have hi' := List.mem_toFinset.mp (hs hi)
  rw [hv] at hj hi'
  refine ⟨⟨⟨i,List.mem_range.mp hi'⟩,(restrict_mem A _).mpr hi⟩,?_⟩
  intro he
  exact hj' ((restrict_mem A ⟨j,List.mem_range.mp hj⟩).mp (he.symm ▸ mem_univ _))

variable {hw : H.WF} {hv : H.verts = List.range n}

/-- The real-valued solution on H in the retained edge order. -/
def values (hw : H.WF) (hv : H.verts = List.range n) (x : Fin n → Fin n → ℝ)
    (e : H.Edge) := x (first hw hv e) (second hw hv e)

theorem cut_sum (hx : Feasible G x) (h : Enumerates x (first hw hv) (second hw hv))
    (A : Finset ℕ) :
    (∑ e ∈ delta H A, values hw hv x e) = cut x (restrict n A) := by
  rw [h.cut_eq hx,delta,sum_filter]
  refine sum_congr rfl ?_
  intro e _
  rw [cut_atom]
  by_cases he : (H.ends e).1 ∈ A ↔ (H.ends e).2 ∈ A <;> simp [first,second,values,he]

theorem data (hx : Feasible G x) (hc : Capped x) (ho : cost x = LP G)
    (h : Enumerates x (first hw hv) (second hw hv)) :
    Slim.Data H (values hw hv x) := by
  refine ⟨h.positive,fun _ => hc _ _,?_,?_⟩
  · intro A ha
    rw [cut_sum hx h]
    exact hx.cuts _ (proper hv ha).1 (proper hv ha).2
  intro e
  obtain ⟨S,hs,he⟩ := tight_at hx ho (h.positive e)
  refine ⟨S.image Fin.val,?_,by rw [cut_sum hx h,restrict_image,he]⟩
  rw [boundary]
  have h1 := restrict_mem (S.image Fin.val) (first hw hv e)
  have h2 := restrict_mem (S.image Fin.val) (second hw hv e)
  rw [restrict_image] at h1 h2
  exact fun hh => hs (h1.trans (hh.trans h2.symm))

theorem strong {y : H.Edge → ℝ} (h : Slim.Data H y) : Strong H 2 := by
  intro A ha
  have hi := (h.cut A ha).trans (sum_le_sum fun e _ => h.cap e)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hi
  exact_mod_cast hi

theorem bridgeless (hw : H.WF) {y : H.Edge → ℝ} (h : Slim.Data H y) : H.IsBridgeless :=
  ⟨(strong h).connected hw (B:=∅) (by simp) (by simp),
    fun e => (strong h).connected hw (B:={e}) (by simp) (by simp)⟩

end Poly.Support
