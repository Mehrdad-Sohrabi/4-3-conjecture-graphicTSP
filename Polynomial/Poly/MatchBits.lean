import Poly.MatchList
import Mathlib.Data.Nat.Size

/-! # Binary size of masses and oracle capacities -/
namespace Poly.Matching
open Finset
variable {E : Type} [DecidableEq E]
variable [Fintype E] {x : Point E} {H : System E} {M : Finset E} {D n q : ℕ}
  {z : Result E} {t : ℚ}

theorem product_size (D d n : ℕ) :
    (D * d ^ n).size ≤ D.size + d.size * n := by
  rw [Nat.size_le,pow_add,pow_mul]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left D (Nat.pow_le_pow_left (Nat.lt_size_self d).le n))
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)

theorem Decomposes.den_size (h : Decomposes H x D n z) :
    z.out.den.size ≤ D.size + (Fintype.card E).size * n :=
  (Nat.size_le_size h.den_bound).trans (product_size _ _ _)

theorem Decomposes.mass_size (h : Decomposes H x D n z) (hx : x.mass ≤ 1)
    (p) (hp : p ∈ z.out.cells) :
    p.mass.size ≤ D.size + (Fintype.card E).size * n := by
  have ht : (Coupling.total z.out.cells : ℚ) ≤ z.out.den := by
    rw [h.total_mass]
    exact mul_le_of_le_one_right (by positivity) hx
  have hle : Coupling.total z.out.cells ≤ z.out.den := by exact_mod_cast ht
  exact (Nat.size_le_size ((Coupling.mass_le_total hp).trans hle)).trans h.den_size

def denom (x : Point E) : ℕ := x.mass.den * ∏ e, (x.r e).den

theorem grid_den (r : ℚ) : Grid r.den r :=
  ⟨r.num,by rw [mul_comm,Rat.mul_den_eq_num]⟩

omit [DecidableEq E] in
theorem denom_ok (x : Point E) : Scaled (denom x) x := by
  refine ⟨Nat.mul_pos x.mass.den_pos (prod_pos fun i _ => (x.r i).den_pos),
    (grid_den _).factor (dvd_mul_right _ _),fun e => (grid_den _).factor ?_⟩
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => (x.r i).den) (mem_univ e)) _

theorem size_mul (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  simpa using product_size a b 1

omit [DecidableEq E] in
theorem denom_size (x : Point E) :
    (denom x).size ≤ x.mass.den.size + ((∑ e, (x.r e).den.size) + 1) := by
  refine (size_mul _ _).trans (Nat.add_le_add_left ?_ _)
  classical
  generalize (univ : Finset E) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [prod_insert he,sum_insert he,add_assoc]
    exact (size_mul _ _).trans (Nat.add_le_add_left ih _)

theorem Grid.repr (h : Grid D t) (hd : 0 < D) (ht : 0 ≤ t) (hle : t ≤ 1) :
    ∃ k : ℕ, k ≤ D ∧ t = (k:ℚ) / D := by
  obtain ⟨a,ha⟩ := h
  have hpos : (0:ℚ) ≤ a := ha ▸ mul_nonneg (by positivity) ht
  have hnat : (a.toNat:ℚ) = a := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by exact_mod_cast hpos)]
  have hle' : (a.toNat:ℚ) ≤ D := by
    rw [hnat,← ha]
    exact mul_le_of_le_one_right (by positivity) hle
  exact ⟨a.toNat,by exact_mod_cast hle',by rw [hnat,← ha,mul_div_cancel_left₀ _ (by positivity)]⟩

theorem eps_grid (hd : 0 < D) (d : ℕ) : Grid (D*(d+1)) (eps D d) := by
  refine ⟨1,?_⟩
  push_cast
  unfold eps
  field_simp

/-- Even a failed separation call is on a common grid of small bit width. -/
theorem query_size (hx : Feasible H x) (hu : x.mass ≤ 1) (hs : Scaled D x)
    (hq : 0 < q) (hcost : q ≤ Fintype.card E + 1) (hg : Grid (D*q) t)
    (hp : 0 ≤ t) (ht : t ≤ cap x M) :
    (D*q).size ≤ D.size + (Fintype.card E+1).size ∧
    (∃ k : ℕ, k ≤ D*q ∧ (x.sub M t).mass = (k:ℚ) / (D*q : ℕ)) ∧
    ∀ e, ∃ k : ℕ, k ≤ D*q ∧ (x.sub M t).r e = (k:ℚ) / (D*q : ℕ) := by
  have h := hs.sub hq hg M
  refine ⟨(size_mul _ _).trans (Nat.add_le_add_left (Nat.size_le_size hcost) _),
    h.mass.repr h.pos (sub_nonneg.mpr (ht.trans (cap_mass _ _))) ((sub_le_self _ hp).trans hu),
    fun e => (h.edge _).repr h.pos (hx.sub_pos ht _) ?_⟩
  have hb : 0 ≤ bit M e := by unfold bit; split <;> norm_num
  exact (sub_le_self _ (mul_nonneg hp hb)).trans ((hx.le_mass _).trans hu)

end Poly.Matching
