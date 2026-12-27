import Poly.MatchSearch

/-! # Computing the maximal extraction by decreasing crossing counts

Each unsuccessful trial is reset at a most violated cut. Its replacement
is computed directly from the original residual, so intermediate resets
never multiply their denominator factors together.
-/
namespace Poly.Matching
open Finset
variable {E : Type} [DecidableEq E]
variable [Fintype E] {H : System E} {O : Oracle E} {x : Point E} {D : ℕ}
  {C M : Finset E} {t s : ℚ}

structure Amount where
  t : ℚ
  q : ℕ

def reduce (x : Point E) (M C : Finset E) : Amount :=
  let q := hits M C - 1
  ⟨slack x C / q, q⟩

omit [Fintype E] in
theorem reduce_eq (h : 1 < hits M C) (x : Point E) :
    (reduce x M C).t * ((hits M C : ℚ) - 1) = slack x C := by
  have hh : (1:ℚ) < hits M C := by exact_mod_cast h
  simp only [reduce, Nat.cast_sub (le_of_lt h),Nat.cast_one]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hh.ne')

structure Trial (H : System E) (x : Point E) (D : ℕ) (M : Finset E) (a : Amount) : Prop where
  pos : 0 < a.t
  cap_le : a.t ≤ cap x M
  grid : Grid (D*a.q) a.t
  qpos : 0 < a.q
  qle : a.q ≤ Fintype.card E
  blocked : Blocked H x M a.t

theorem initial (hd : 1 ≤ Fintype.card E) (hs : Scaled D x)
    (hp : 0 < x.mass) (hm : Supported x M) :
    Trial H x D M ⟨cap x M,1⟩ := by
  exact ⟨cap_pos hp hm,le_rfl,by simpa using hs.cap_grid M,Nat.one_pos,hd,.inl rfl⟩

variable {a : Amount}

theorem trial_reduce (hx : Feasible H x) (hs : Scaled D x)
    (hp : Pass H (x.sub M s)) (hs' : 0 < s) (ha : Trial H x D M a)
    (hc : H.odd C) (hv : slack (x.sub M a.t) C < 0) :
    Trial H x D M (reduce x M C) ∧ (reduce x M C).t < a.t := by
  have hh := forced hx hc hv ha.pos.le
  have hq : 0 < hits M C - 1 := by omega
  have hq' : 0 < (hits M C : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hh)
  have he := reduce_eq hh x
  have ht : (reduce x M C).t < a.t := by
    rw [slack_sub] at hv
    exact lt_of_mul_lt_mul_right (by rw [he]; exact sub_neg.mp hv) hq'.le
  have he' := hp C hc
  rw [slack_sub] at he'
  have hp' : 0 < (reduce x M C).t := by
    exact pos_of_mul_pos_left (by rw [he]; linarith [mul_pos hs' hq']) hq'.le
  refine ⟨⟨hp',ht.le.trans ha.cap_le,(hs.slack C).divide hq,hq,
    (Nat.sub_le _ _).trans (hits_le M C),.inr ⟨C,hc,hh,?_⟩⟩,ht⟩
  rw [slack_sub,he,sub_self]

omit [Fintype E] in
/-- The least slack at t becomes zero at s. Any row negative at s
then has strictly smaller slope magnitude. -/
theorem fewer {S : Finset E} (h : s < t)
    (hz : slack (x.sub M s) C = 0)
    (hmin : slack (x.sub M t) C ≤ slack (x.sub M t) S)
    (hv : slack (x.sub M s) S < 0) : hits M S < hits M C := by
  rw [slack_sub] at hz hv
  simp only [slack_sub] at hmin
  by_contra! hn
  have h' : (hits M C : ℚ) ≤ hits M S := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h')]

def Run.oneCut {A : Type} (z : Run A) : Run A := ⟨z.out,z.weighted,z.separated+1⟩

def reset (O : Oracle E) (x : Point E) (M : Finset E) (a : Amount) : ℕ → Run Amount
  | 0 => ⟨a,0,0⟩
  | n+1 =>
    match O.sep (x.sub M a.t) with
    | none => ⟨a,0,1⟩
    | some C => (reset O x M (reduce x M C) n).oneCut

structure Ready (H : System E) (x : Point E) (D : ℕ) (M : Finset E) (n : ℕ)
    (z : Run Amount) : Prop where
  trial : Trial H x D M z.out
  passed : Pass H (x.sub M z.out.t)
  calls : z.weighted = 0
  tests : z.separated ≤ n

theorem reset_ok (ho : Correct H O) (hx : Feasible H x) (hs : Scaled D x)
    (hp : Pass H (x.sub M s)) (hs' : 0 < s) (ha : Trial H x D M a)
    (n : ℕ) (hn : ∀ C, H.odd C → slack (x.sub M a.t) C < 0 → hits M C ≤ n) :
    Ready H x D M n (reset O x M a n) := by
  induction n generalizing a with
  | zero =>
    refine ⟨ha,?_,rfl,le_rfl⟩
    intro C hc
    by_contra! h
    have := forced hx hc h ha.pos.le
    have := hn C hc h
    omega
  | succ n ih =>
    have hz := ho.sep (x.sub M a.t) (hx.sub_pos ha.cap_le)
    rw [reset]
    cases h : O.sep (x.sub M a.t) with
    | none =>
      rw [h] at hz
      exact ⟨ha,hz,rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
    | some C =>
      rw [h] at hz
      obtain ⟨hc,hv,hmin⟩ := hz
      obtain ⟨ha',hlt⟩ := trial_reduce hx hs hp hs' ha hc hv
      have eq : slack (x.sub M (reduce x M C).t) C = 0 := by
        rw [slack_sub,reduce_eq (forced hx hc hv ha.pos.le),sub_self]
      have z := ih ha' (fun S hS hS' =>
        Nat.le_of_lt_succ (lt_of_lt_of_le (fewer hlt eq (hmin S hS) hS') (hn C hc hv)))
      exact ⟨z.trial,z.passed,z.calls,Nat.succ_le_succ z.tests⟩

theorem Trial.maximal (ha : Trial H x D M a)
    (h : Feasible H (x.sub M t)) : t ≤ a.t := by
  rcases ha.blocked with he|⟨C,hc,hh,hz⟩
  · rw [he]
    rcases cap_mem x M with hμ|⟨e,he,hr⟩
    · rw [hμ]
      exact sub_nonneg.mp h.mass
    rw [← hr]
    simpa [Point.sub,bit,he] using h.pos e
  have h' := h.slack hc
  rw [slack_sub] at h' hz
  have hp : 0 < (hits M C : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hh)
  exact le_of_mul_le_mul_right (by linarith) hp

end Poly.Matching
