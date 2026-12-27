import Poly.LPCover
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.GetD

/-! Explicit matrix order for finite vertex labels. Compositional orders
for products and sums give executable enumerations without a choice step. -/
namespace Poly.Face
open Finset
variable {I J V : Type} {m n : ℕ}

structure Index (I : Type) where
  size : ℕ
  atIndex : Fin size ≃ I

namespace Index

def fin (n : ℕ) : Index (Fin n) := ⟨n,Equiv.refl _⟩
def bit : Index Bool := ⟨2,finTwoEquiv⟩
def pair (a : Index I) (b : Index J) : Index (I × J) :=
  ⟨a.size * b.size,finProdFinEquiv.symm.trans (Equiv.prodCongr a.atIndex b.atIndex)⟩
def either (a : Index I) (b : Index J) : Index (I ⊕ J) :=
  ⟨a.size + b.size,finSumFinEquiv.symm.trans (Equiv.sumCongr a.atIndex b.atIndex)⟩

variable (a : Index V)

def cells : Index (Cell V) :=
  (a.pair a).either (a.pair (a.pair a))
def rules : Index (Rule V) :=
  ((a.pair a).pair (fin 3)).either
    (((a.pair (a.pair a)).pair (fin 3)).either ((a.pair a).pair bit))
def cols : Index (Col V) := (a.pair a).either a
def labels (rows : Rows V) : Index (Labels rows) :=
  (((a.pair a).pair (fin 4)).either
    ((a.pair (fin 5)).either (a.pair (a.pair a)))).either (fin rows.length)

theorem size_eq [Fintype V] : a.size = Fintype.card V := by
  simpa using Fintype.card_congr a.atIndex

end Index

def coeffs (e : Fin n ≃ J) (a : J → ℤ) := List.ofFn (fun j => a (e j))
def decodeQ (e : Fin n ≃ J) (w : List ℚ) : J → ℚ := fun j => w.getD (e.symm j).val 0

@[simp] theorem coeffs_length (e : Fin n ≃ J) (a : J → ℤ) :
    (coeffs e a).length = n := List.length_ofFn

@[simp] theorem coeffs_get (e : Fin n ≃ J) (a : J → ℤ) (j : Fin n) :
    (coeffs e a).getD j.val 0 = a (e j) := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp [coeffs]

theorem linear_eq [Fintype J] (e : Fin n ≃ J) (a : J → ℤ) (x : Fin n → ℝ) :
    (∑ j : Fin n, ((coeffs e a).getD j.val 0 : ℝ) * x j) = linear a (x ∘ e.symm) := by
  rw [linear,← Equiv.sum_comp e]
  simp only [coeffs_get,Function.comp_apply,Equiv.symm_apply_apply]

theorem linear_eq_q [Fintype J] (e : Fin n ≃ J) (a : J → ℤ) (x : List ℚ) :
    (∑ j : Fin n, ((coeffs e a).getD j.val 0 : ℝ) * (x.getD j.val 0 : ℝ)) =
      linear a (rvec (decodeQ e x)) :=
  linear_eq e a (fun j => (x.getD j.val 0 : ℝ))

end Poly.Face
