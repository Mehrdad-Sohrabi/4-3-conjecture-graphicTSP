import Poly.MatchIndexed
import Poly.MatchBounds

/-! # Bit magnitudes of the rows and costs sent to exact optimization -/
namespace Poly.Matching
open Finset
variable {V E J : Type} [Fintype E] [Fintype V] [Fintype J]
  {x : Point E} {D K : ℕ} {t : ℚ}

theorem Grid.den_le (h : Grid D t) (hd : 0 < D) : t.den ≤ D := by
  obtain ⟨z,hz⟩ := h
  have he : t = Rat.divInt z D := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,← hz,mul_div_cancel_left₀ _ (by positivity)]
  rw [he]
  exact Nat.le_of_dvd hd (by exact_mod_cast Rat.den_dvd z (D:ℤ))

theorem Small.den_le (h : Small K x) : denom x ≤ K ^ (Fintype.card E+1) := by
  obtain ⟨D,hd,hs,_⟩ := h
  rw [denom,pow_succ']
  refine Nat.mul_le_mul ((hs.mass.den_le hs.pos).trans hd) ?_
  simpa using prod_le_prod (s:=univ) (f:=fun i => (x.r i).den) (g:=fun _ => K)
    (fun e _ => ((hs.edge e).den_le hs.pos).trans hd)

def BoundedInt (B : ℕ) (v : ℚ) := ∃ k : ℤ, v = k ∧ |k| ≤ (B:ℤ)

def capBound (K d n : ℕ) := K^(d+1) * (n+1)

theorem perturbed_bound (h : Small K x) (e : E ⊕ V) :
    BoundedInt (capBound K (Fintype.card E) (Fintype.card V)) ((Cuts.perturbed V x).r e) := by
  have hd := h.den_le
  obtain ⟨D,hD,hs,_,_,hh⟩ := h
  cases e with
  | inl e =>
    obtain ⟨a,ha⟩ := (denom_ok x).edge e
    have h₀ : (0:ℚ) ≤ a := ha ▸ mul_nonneg (by positivity) (hh e).1
    have h₁ : (a:ℚ) ≤ denom x := by rw [← ha]; exact mul_le_of_le_one_right (by positivity) (hh e).2
    have h₂ : 0 ≤ a := by exact_mod_cast h₀
    have h₃ : a ≤ (denom x:ℤ) := by exact_mod_cast h₁
    refine ⟨a * (Fintype.card V + 1),?_,?_⟩
    · change ((denom x:ℚ) * ((Fintype.card V:ℚ)+1)) * x.r e = _
      push_cast
      rw [← ha]
      ring
    rw [abs_of_nonneg (by positivity)]
    unfold capBound
    push_cast
    exact mul_le_mul_of_nonneg_right (h₃.trans (by exact_mod_cast hd)) (by positivity)
  | inr v =>
    have hp : 0 < K := hs.pos.trans_le hD
    exact ⟨1,by simp [Cuts.perturbed],by rw [abs_one]; exact_mod_cast
      (show 1 ≤ capBound K (Fintype.card E) (Fintype.card V) by exact Nat.mul_pos (pow_pos hp _) (Nat.succ_pos _))⟩

namespace Linear

theorem bounded_row {u : Point J} {B : ℕ} (hu : ∀ j, BoundedInt B (u.r j))
    (hv : BoundedInt B u.mass) :
    (∀ j, |(integerRow u).1 j| ≤ (B:ℤ)) ∧ |(integerRow u).2| ≤ (B:ℤ) := by
  have hd : denom u = 1 := by
    have h₁ (j) : (u.r j).den = 1 := by
      obtain ⟨k,hk,_⟩ := hu j
      rw [hk,Rat.den_intCast]
    obtain ⟨k,hk,_⟩ := hv
    simp [denom,hk,h₁]
  have hh (v : ℚ) (h : BoundedInt B v) : |integral (denom u) v| ≤ (B:ℤ) := by
    obtain ⟨k,rfl,hk⟩ := h
    simpa [integral,hd] using hk
  exact ⟨fun j => hh _ (hu j),hh _ hv⟩

variable [DecidableEq E] [DecidableEq V]

theorem matrix_bounds (a b : E → V) (x : Point E) (s t : V)
    (i : Rows E ⊕ Cols V E × Bool) :
    let p := integerMatrix (matrix a b x s t) i
    (∀ j, |p.1 j| ≤ 3) ∧ |p.2| ≤ 3 := by
  have hh₀ : BoundedInt 3 0 := ⟨0,by norm_num⟩
  have hh₁ : BoundedInt 3 1 := ⟨1,by norm_num⟩
  have hh₂ : BoundedInt 3 (-1) := ⟨-1,by norm_num⟩
  have hh₃ : BoundedInt 3 (-2) := ⟨-2,by norm_num⟩
  rcases i with i|⟨j,k⟩
  · apply bounded_row (B:=3)
    · intro j
      rcases i with k|⟨e,k⟩ <;> cases k <;>
        simp only [matrix,entry] <;> split_ifs <;> norm_num <;> assumption
    rcases i with k|⟨e,k⟩ <;> cases k <;> simp only [matrix] <;>
      assumption
  cases k <;> constructor
  all_goals first | intro v; simp only [integerMatrix]; split <;> norm_num | norm_num [integerMatrix]

end Linear
end Poly.Matching
