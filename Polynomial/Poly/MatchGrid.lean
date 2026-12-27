import Poly.MatchCore

/-! # Common denominators and a rational test for exact tightness -/
namespace Poly.Matching
open Finset
variable {E : Type} [DecidableEq E]
variable {D q : ℕ} {x : Point E} {H : System E} {C M : Finset E} {s t : ℚ}

def Grid (D : ℕ) (t : ℚ) : Prop := ∃ z : ℤ, (D : ℚ) * t = z

structure Scaled (D : ℕ) (x : Point E) : Prop where
  pos : 0 < D
  mass : Grid D x.mass
  edge : ∀ e, Grid D (x.r e)

theorem Grid.sub (hs : Grid D s) (ht : Grid D t) : Grid D (s - t) := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  exact ⟨a-b,by rw [mul_sub,ha,hb,Int.cast_sub]⟩

theorem Grid.factor (hs : Grid D s) (hd : D ∣ q) : Grid q s := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨k,rfl⟩ := hd
  refine ⟨a*k,?_⟩
  push_cast
  rw [← ha]
  ring

theorem Grid.divide (hs : Grid D s) (hq : 0 < q) : Grid (D*q) (s/q) := by
  obtain ⟨a,ha⟩ := hs
  refine ⟨a,?_⟩
  rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (show (q:ℚ) ≠ 0 by positivity),ha]

theorem Grid.unit (hs : Grid D s) (hd : 0 < D) (hp : 0 < s) : 1 ≤ (D:ℚ)*s := by
  obtain ⟨a,ha⟩ := hs
  rw [ha]
  have ha' : (0 : ℚ) < a := ha ▸ (show 0 < (D:ℚ)*s by positivity)
  exact_mod_cast (show 1 ≤ a from Int.add_one_le_of_lt (by exact_mod_cast ha'))

omit [DecidableEq E] in
theorem Scaled.slack (h : Scaled D x) (C : Finset E) : Grid D (slack x C) := by
  apply Grid.sub _ h.mass
  choose a ha using h.edge
  refine ⟨∑ e ∈ C, a e,?_⟩
  simp only [row,mul_sum,ha,Int.cast_sum]

omit [DecidableEq E] in
theorem Scaled.cap_grid (h : Scaled D x) (M : Finset E) : Grid D (cap x M) := by
  rcases cap_mem x M with he|⟨e,_,he⟩
  · exact he.symm ▸ h.mass
  rw [← he]
  exact h.edge e

theorem Scaled.sub (h : Scaled D x) (hq : 0 < q) (ht : Grid (D*q) t) (M : Finset E) :
    Scaled (D*q) (x.sub M t) := by
  have hd : D ∣ D*q := dvd_mul_right _ _
  refine ⟨Nat.mul_pos h.pos hq,(h.mass.factor hd).sub ht,?_⟩
  intro e
  by_cases he : e ∈ M
  · simpa [Point.sub,bit,he] using ((h.edge e).factor hd).sub ht
  simpa [Point.sub,bit,he] using (h.edge e).factor hd

def eps (D d : ℕ) : ℚ := 1 / ((D:ℚ) * ((d:ℚ)+1))

theorem eps_pos (hd : 0 < D) (d : ℕ) : 0 < eps D d := by
  unfold eps
  positivity

theorem eps_lt (hd : 0 < D) (d : ℕ) : eps D d * d * D < 1 := by
  have h : eps D d * ((d:ℚ)+1) * D = 1 := by
    unfold eps
    field_simp
  have : 0 < eps D d * D := mul_pos (eps_pos hd d) (by positivity)
  linarith

theorem eps_le (hd : 0 < D) (d : ℕ) (hs : Grid D s) (hp : 0 < s) : eps D d ≤ s := by
  rw [eps,div_le_iff₀ (by positivity)]
  nlinarith [hs.unit hd hp, show 0 ≤ (s * D) * d by positivity]

omit [DecidableEq E] in
theorem Scaled.eps_cap (h : Scaled D x) (hp : 0 < x.mass) (hm : Supported x M) (d : ℕ) :
    eps D d ≤ cap x M := eps_le h.pos d (h.cap_grid M) (cap_pos hp hm)

/-- A violation at the small test mass certifies an old tight odd row. -/
theorem test_tight [Fintype E] (h : Feasible H x) (hs : Scaled D x) (hc : H.odd C)
    (hv : slack (x.sub M (eps D (Fintype.card E))) C < 0) : slack x C = 0 := by
  let d := Fintype.card E
  have hd := hs.pos
  have hle : (hits M C : ℚ) - 1 ≤ d := by
    have : (hits M C : ℚ) ≤ d := by exact_mod_cast hits_le M C
    linarith
  by_contra hn
  have hu := (hs.slack C).unit hd (lt_of_le_of_ne (h.slack hc) (Ne.symm hn))
  rw [slack_sub] at hv
  have hlt : slack x C < eps D d * d :=
    lt_of_lt_of_le (sub_neg.mp hv) (mul_le_mul_of_nonneg_left hle (eps_pos hd d).le)
  linarith [mul_lt_mul_of_pos_right hlt (show (0:ℚ) < D by positivity),eps_lt hd d]

end Poly.Matching
