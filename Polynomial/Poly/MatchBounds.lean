import Poly.MatchBits

/-! # Bounds on all queries

Changing either oracle on inputs outside the claimed size bounds leaves
the computation unchanged.
-/
namespace Poly.Matching
open Finset
variable {E : Type} [DecidableEq E]
variable [Fintype E] {H : System E} {O P : Oracle E} {x : Point E} {D K : ℕ}
  {M : Finset E}

def Small (K : ℕ) (x : Point E) : Prop :=
  ∃ D ≤ K, Scaled D x ∧ 0 ≤ x.mass ∧ x.mass ≤ 1 ∧ ∀ e, 0 ≤ x.r e ∧ x.r e ≤ 1

structure Agree (O P : Oracle E) (K : ℕ) : Prop where
  solve : ∀ w, (∀ e, w e ≤ Fintype.card E + 1) → O.solve w = P.solve w
  sep : ∀ x, Small K x → O.sep x = P.sep x

omit [Fintype E] in
theorem query_small {q : ℕ} {t : ℚ} (hx : Feasible H x) (hu : x.mass ≤ 1)
    (hs : Scaled D x) (hK : D*q ≤ K) (hq : 0 < q)
    (hg : Grid (D*q) t) (hp : 0 ≤ t) (ht : t ≤ cap x M) :
    Small K (x.sub M t) := by
  refine ⟨_,hK,hs.sub hq hg _,sub_nonneg.mpr (ht.trans (cap_mass _ _)),
    (sub_le_self _ hp).trans hu,fun e => ⟨hx.sub_pos ht _,?_⟩⟩
  have hb : 0 ≤ bit M e := by unfold bit; split <;> norm_num
  exact (sub_le_self _ (mul_nonneg hp hb)).trans ((hx.le_mass _).trans hu)

theorem search_agree (ho : Correct H O) (he : Agree O P K)
    (hx : Feasible H x) (hp : 0 < x.mass) (hu : x.mass ≤ 1)
    (hs : Scaled D x) (hK : D*(Fintype.card E+1) ≤ K)
    {R : List (Finset E)} (hr : Required H x R) (n : ℕ)
    (hn : R.length + n ≤ Fintype.card E+1) :
    search O x D R n = search P x D R n := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have hw := he.solve (costs x R) (fun e => (costs_bound x R e).trans (by omega))
    obtain ⟨_,hm,_⟩ := solve_required ho hx hp hr
    have ht := (eps_pos hs.pos (Fintype.card E)).le
    have hsmall := query_small hx hu hs hK (Nat.succ_pos _) (eps_grid hs.pos _) ht
      (hs.eps_cap hp hm _)
    have ha := he.sep _ hsmall
    simp only [search,← hw,← ha]
    cases h : O.sep (x.sub (O.solve (costs x R)) (eps D (Fintype.card E))) with
    | none => rfl
    | some C =>
      have hz := ho.sep _ (hx.sub_pos (hs.eps_cap hp hm (Fintype.card E)))
      rw [h] at hz
      obtain ⟨hc,hv,_⟩ := hz
      have hr' : Required H x (C::R) := by
        intro S hS
        rcases List.mem_cons.mp hS with rfl|hh
        · exact ⟨hc,test_tight hx hs hc hv⟩
        exact hr S hh
      exact congrArg Run.both (ih hr' (by rw [List.length_cons];omega))

theorem reset_agree (ho : Correct H O) (he : Agree O P K)
    (hx : Feasible H x) (hu : x.mass ≤ 1) (hs : Scaled D x)
    (hK : D*(Fintype.card E+1) ≤ K)
    {s : ℚ} (hp : Pass H (x.sub M s)) (hs' : 0 < s)
    {a : Amount} (ha : Trial H x D M a) (n : ℕ) :
    reset O x M a n = reset P x M a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have hsmall := query_small hx hu hs
      ((Nat.mul_le_mul_left D (Nat.le_succ_of_le ha.qle)).trans hK) ha.qpos
      ha.grid ha.pos.le ha.cap_le
    simp only [reset,← he.sep _ hsmall]
    cases h : O.sep (x.sub M a.t) with
    | none => rfl
    | some C =>
      have hz := ho.sep _ (hx.sub_pos ha.cap_le)
      rw [h] at hz
      obtain ⟨hc,hv,_⟩ := hz
      exact congrArg Run.oneCut (ih (trial_reduce hx hs hp hs' ha hc hv).1)

theorem extract_agree (ho : Correct H O) (he : Agree O P K)
    (hd : 1 ≤ Fintype.card E) (hx : Feasible H x) (hp : 0 < x.mass) (hu : x.mass ≤ 1)
    (hs : Scaled D x) (hK : D*(Fintype.card E+1) ≤ K) :
    extract O x D = extract P x D := by
  have h₁ := search_agree ho he hx hp hu hs hK (R:=[]) (by simp [Required])
    (Fintype.card E+1) (by simp)
  have a := find_ok ho hx hp hs
  have h₂ := reset_agree ho he hx hu hs hK a.passed (eps_pos hs.pos _)
    (initial (H:=H) hd hs hp a.supported) (Fintype.card E)
  simp only [extract,← h₁,← h₂]

theorem loop_agree (ho : Correct H O) (he : Agree O P K)
    (hd : 1 ≤ Fintype.card E) (hx : Feasible H x) (hu : x.mass ≤ 1) (hs : Scaled D x)
    (n : ℕ) (hk : D*(Fintype.card E+1)^n ≤ K) :
    loop O x D n = loop P x D n := by
  induction n generalizing x D with
  | zero => rfl
  | succ n ih =>
    by_cases hz : x.mass = 0
    · simp [loop,hz]
    have hp := lt_of_le_of_ne hx.mass (Ne.symm hz)
    have ha := extract_ok ho hd hx hs hp
    rw [pow_succ',← mul_assoc] at hk
    have h₀ := extract_agree ho he hd hx hp hu hs
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans hk)
    have h₁ := ih ha.feasible ((sub_le_self _ ha.pos.le).trans hu) ha.scaled
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ_of_le ha.qle))).trans hk)
    simp only [loop,hz,ite_false,← h₀,h₁]

theorem decompose_agree (ho : Correct H O) (hd : 1 ≤ Fintype.card E)
    (hx : Feasible H x) (hu : x.mass ≤ 1) (hs : Scaled D x)
    (he : Agree O P (D*(Fintype.card E+1)^(Fintype.card E+1))) :
    decompose O x D = decompose P x D :=
  loop_agree ho he hd hx hu hs _ le_rfl

end Poly.Matching
