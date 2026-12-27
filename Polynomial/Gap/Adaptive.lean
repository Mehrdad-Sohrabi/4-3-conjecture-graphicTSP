import Gap.AdaptiveLift

/-! # Strict adaptive bounds for two and three terminals

Given the two local families of admissible cycle orientations and one
perfect matching with mixed spare status on both cycles, we construct
the tours in (3) and (4). The two families need no probabilistic input.
The proof uses the same kernel matching for every subdivision label.
-/

namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Terminal
open scoped Classical
noncomputable section

variable {V E X Y : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
variable {s r t : V} {J : MGraph} {φ : E → J.Edge} {A : Variations G t J φ X Y}

theorem Saving.two_terminal (h : Saving A) {dummy : J.Edge}
    (ha : TwoCompletion A s dummy) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨I,inst,p,B,x,y,hp,hs⟩ := h
  let O (i) := A.orient (x i) (y i)
  let L (i) := (O i).size φ (B i)
  obtain ⟨c,o,hc,ho,hle⟩ := best_states p (fun i => B i dummy) L hp.nonneg
    hp.total (hp.marginals dummy)
  have hlt : L c + 2 * L o < 4 * (Fintype.card V : ℝ) - 5 := hle.trans_lt hs
  refine ⟨(O c).matrix φ (B c),(O o).matrix φ (B o),
    (ha.realize _ _ (hp.perfect c)).1 hc,(ha.realize _ _ (hp.perfect o)).2 ho,?_⟩
  rw [Order.length_matrix,Order.length_matrix]
  obtain ⟨m,hm⟩ := (O c).size_nat φ (B c)
  obtain ⟨n,hn⟩ := (O o).size_nat φ (B o)
  unfold L at hlt
  rw [hm,hn] at hlt ⊢
  have hi := integer_saving (m := m + 2 * n) (n := Fintype.card V) (by push_cast; exact hlt)
  push_cast at hi
  exact hi

theorem Saving.three_terminal (h : Saving A) {spoke : Fin 3 → J.Edge}
    (ha : ThreeCompletion A s r spoke) (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨I,inst,p,B,x,y,hp,hs⟩ := h
  let O (i) := A.orient (x i) (y i)
  let L (i) := (O i).size φ (B i)
  let D (i) (j) := B i (spoke j)
  let m (i) := (O i).matrix φ (B i)
  have ht (i) : (if D i 0 then 1 else 0) + (if D i 1 then 1 else 0) +
      (if D i 2 then 1 else 0) = 2 := ha.pair (x i) (y i) (hp.perfect i)
  obtain ⟨k,hk,hle⟩ := Hub.best_three p D L hp.nonneg hp.total (fun _ => hp.marginals _) ht
  have hreal (i : I) (u w : V) (h : ∀ v, (if s = v ∧ D i 0 then 1 else 0) +
      (if r = v ∧ D i 1 then 1 else 0) + (if t = v ∧ D i 2 then 1 else 0) =
      if v = u ∨ v = w then 1 else 0) : OpenTour G u w (m i) :=
    ha.realize _ _ (hp.perfect i) u w h
  have on : ∀ i j : Fin 3, i ≠ j → D (k i) j = true := by
    intro i j hij
    have off := hk i
    have h := ht (k i)
    fin_cases i <;> fin_cases j <;> simp at off h hij ⊢ <;> grind
  have pair (u w v : V) (hne : u ≠ w) :
      (if u = v then (1 : ℕ) else 0) + (if w = v then 1 else 0) =
        if v = u ∨ v = w then 1 else 0 := by
    split_ifs <;> grind
  refine ⟨m (k 2),m (k 1),m (k 0),hreal _ _ _ ?_,hreal _ _ _ ?_,hreal _ _ _ ?_,?_⟩
  · intro v
    simpa only [hk 2, on 2 0 (by decide), on 2 1 (by decide), Bool.false_eq_true,
      and_false, and_true, ite_false, add_zero, zero_add] using pair _ _ v hsr
  · intro v
    simpa only [hk 1, on 1 0 (by decide), on 1 2 (by decide), Bool.false_eq_true,
      and_false, and_true, ite_false, add_zero, zero_add] using pair _ _ v hst
  · intro v
    simpa only [hk 0, on 0 1 (by decide), on 0 2 (by decide), Bool.false_eq_true,
      and_false, and_true, ite_false, add_zero, zero_add] using pair _ _ v hrt
  have hlt := hle.trans_lt hs
  rw [Fin.sum_univ_three] at hlt
  unfold L at hlt
  simp only [m,Order.length_matrix]
  obtain ⟨a,ha⟩ := (O (k 0)).size_nat φ (B (k 0))
  obtain ⟨b,hb⟩ := (O (k 1)).size_nat φ (B (k 1))
  obtain ⟨c,hc⟩ := (O (k 2)).size_nat φ (B (k 2))
  rw [ha,hb,hc] at hlt ⊢
  have hi := integer_saving (m := a + b + c) (n := Fintype.card V) (by push_cast; exact hlt)
  push_cast at hi
  linarith

/-- Section 8, inequality (3) under the two local orientation rules
and a perfect matching with both statuses on each cycle. -/
theorem two_terminal_strict (h : Primitive J) {dummy : J.Edge} (ha : TwoCompletion A s dummy)
    {M : J.Edge → Prop} (hM : IsPerfectMatching J M) (hC : Mixed A.C M) (hD : Mixed A.D M) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  (saving_of_matching A h hM hC hD).two_terminal ha

/-- Section 8, inequality (4) with the corresponding hub completion. -/
theorem three_terminal_strict (h : Primitive J) {spoke : Fin 3 → J.Edge}
    (ha : ThreeCompletion A s r spoke) (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t)
    {M : J.Edge → Prop} (hM : IsPerfectMatching J M) (hC : Mixed A.C M) (hD : Mixed A.D M) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  (saving_of_matching A h hM hC hD).three_terminal ha hsr hst hrt

end
end Gap.Adaptive
