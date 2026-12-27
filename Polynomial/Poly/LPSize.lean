import Poly.LP

/-! Magnitudes for every system on every branch of the LP decision tree. -/
namespace Poly.Face
variable {V : Type} [DecidableEq V]

def Tiny (m : ℕ) (p : Ineq V) : Prop :=
  (∀ j, |p.1 j| ≤ 3) ∧ |p.2| ≤ (m : ℤ)

private theorem tiny_base (n : ℕ) (c : Mask V) (r : Label V) :
    Tiny (n+3) (baseRow n c r) := by
  have he (a b : V) (i : Col V) : 0 ≤ edge a b i ∧ edge a b i ≤ 1 := by
    simp only [edge]; split <;> omega
  have ht (a : V) (i : Col V) : 0 ≤ epi a i ∧ epi a i ≤ 1 := by
    simp only [epi]; split <;> omega
  have hd (a : V) (i : Col V) : 0 ≤ degree a i ∧ degree a i ≤ 1 := by
    cases i <;> simp [degree]; split <;> omega
  rcases r with (⟨⟨a,b⟩,k⟩|⟨a,k⟩|⟨a,b,d⟩)
  · fin_cases k <;> simp only [baseRow] <;> try split
    all_goals
      constructor
      · intro i
        simp only [Pi.neg_apply,Pi.zero_apply,Pi.sub_apply,abs_le]
        have := he a b i
        have := he b a i
        omega
      · simp only [abs_le]; omega
  · fin_cases k <;> simp only [baseRow] <;> try split
    all_goals
      constructor
      · intro i
        simp only [Pi.neg_apply,Pi.zero_apply,Pi.sub_apply,abs_le]
        have := ht a i
        have := hd a i
        omega
      · simp only [abs_le]; omega
  · rw [baseRow]
    split
    · constructor
      · intro i; simp only [Pi.add_apply,abs_le]
        have := he a b i; have := he b d i; have := he d a i; omega
      · simp only [abs_le]; omega
    · simp [Tiny]; omega

private theorem tiny_extra (p : Goal V × ℕ) : Tiny p.2 (extraRow p) := by
  rcases p with ⟨g,m⟩
  cases g with
  | deviation => simp [Tiny,extraRow]
  | mass => simp [Tiny,extraRow]
  | zero e =>
    rw [extraRow]
    split
    · simp [Tiny,edge]; intro i j; split <;> norm_num
    simp [Tiny]
  | entry e => simp [Tiny,extraRow,edge]; intro i j; split <;> norm_num

theorem small_coefficients {N M : ℕ} (c : Mask V) (n : ℕ) {rows : Rows V}
    (hr : Small N M rows) (i : Labels rows) :
    Tiny (max (n+3) M) (matrix n c rows i) := by
  cases i with
  | inl i =>
    obtain ⟨ha,hb⟩ := tiny_base n c i
    exact ⟨ha,hb.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
  | inr i =>
    obtain ⟨ha,hb⟩ := tiny_extra (rows.get i)
    exact ⟨ha,hb.trans (Int.ofNat_le.mpr ((hr.2 _ (rows.get_mem i)).trans (le_max_right _ _)))⟩

end Poly.Face
