import Gap.TerminalHub

/-! # The three-terminal basic bound (*) in Section 8

Exactly two spokes are selected at the auxiliary hub in every outcome.
Each pair therefore occurs with probability one third. Using the cheapest
realization in each of the three classes proves the sum bound.
-/

namespace Gap
open Finset Labelled Slots
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
namespace Terminal.Hub

theorem best_three {I : Type} [Fintype I] (p : I → ℝ) (B : I → Fin 3 → Bool) (L : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : (∑ i, p i) = 1)
    (hm : ∀ j, (∑ i, if B i j then p i else 0) = 2/3)
    (ht : ∀ i, (if B i 0 then 1 else 0) + (if B i 1 then 1 else 0) +
      (if B i 2 then 1 else 0) = 2) :
    ∃ k : Fin 3 → I, (∀ j, B (k j) j = false) ∧
      (∑ j, L (k j)) ≤ ∑ i, p i * (3 * L i) := by
  have he (j : Fin 3) : (∑ i, if B i j = false then p i else 0) = 1/3 := by
    have h : (∑ i, if B i j = false then p i else 0) +
        (∑ i, if B i j then p i else 0) = ∑ i, p i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by cases h' : B i j <;> simp
    linarith [hm j]
  have hn (j : Fin 3) : (univ.filter fun i => B i j = false).Nonempty := by
    have h := he j
    rw [← sum_filter] at h
    by_contra! hh
    rw [hh,sum_empty] at h
    linarith
  choose k hk hl using fun j => exists_min_image _ L (hn j)
  refine ⟨k,fun j => (mem_filter.mp (hk j)).2,?_⟩
  calc
    _ = ∑ j, ∑ i, (if B i j = false then p i else 0) * (3 * L (k j)) := by
      apply sum_congr rfl
      intro j _
      rw [← sum_mul,he]
      ring
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      have h (j : Fin 3) (hj : B i j = false) : p i * (3 * L (k j)) ≤ p i * (3 * L i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hl j i (mem_filter.mpr ⟨hi,hj⟩)) (by norm_num)) (hp i)
      rw [Fin.sum_univ_three]
      have h' := ht i
      cases h0 : B i 0 <;> cases h1 : B i 1 <;> cases h2 : B i 2 <;>
        simp [h0,h1,h2] at h' ⊢
      · exact h 0 h0
      · exact h 1 h1
      · exact h 2 h2

variable (a b : E → V) (s r t : V)

theorem realize_open (ha : ∀ e, G.Adj (a e) (b e)) (f : V → ℕ)
    (hd : ∀ e, f (b e) < f (a e)) (R : E → Bool)
    (hcov : ∀ v, v ≠ t → Covered (src a) (dst b s r t) (Sum.elim R (fun _ => false)) (some v))
    (C : E ⊕ Fin 3 → Bool)
    (hC : ∀ v, Even ((inc (src a) (dst b s r t) v).filter (fun e => C e)).card ∧
      ((inc (src a) (dst b s r t) v).card = 3 →
        ((inc (src a) (dst b s r t) v).filter (fun e => C e)).card = 2))
    (u w : V)
    (he : ∀ v, (if s = v ∧ C (.inr 0) then 1 else 0) +
      (if r = v ∧ C (.inr 1) then 1 else 0) + (if t = v ∧ C (.inr 2) then 1 else 0) =
      if v = u ∨ v = w then 1 else 0) :
    OpenTour G u w (matrix a b (copies R (fun e => C (.inl e)))) := by
  let M := copies R (fun e => C (.inl e))
  have hex (v : V) (hv : v ≠ t) : ∃ e, a e = v ∧ 0 < M e := by
    obtain ⟨e,h₁,h₂⟩ := survives (src a) (dst b s r t) (Sum.elim R (fun _ => false))
      C (some v) (hcov v hv) (hC (some v)).2
    cases e with
    | inr i => exact by simp [src] at h₁
    | inl e => exact ⟨e, Option.some.inj h₁, h₂⟩
  have hev (v) : Even (∑ e ∈ inc a b v, (M e + M e)) :=
    even_sum _ (fun e _ => ⟨M e, rfl⟩)
  have h2 := matrix_tour a b (fun e => M e + M e) ha hev t f hd (by
    intro v hv; obtain ⟨e,h₁,h₂⟩ := hex v hv; exact ⟨e,h₁,by omega⟩)
  have heq : matrix a b (fun e => M e + M e) = matrix a b M + matrix a b M := by
    funext i j
    simp only [matrix, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> omega
  rw [heq] at h2
  refine ⟨matrix_symm a b M, ?_, ?_, ?_⟩
  · intro i j hij
    have := h2.supp i j hij
    simp only [Pi.add_apply] at this
    change matrix a b M i j = 0
    omega
  · intro v
    have h := (hC (some v)).1
    rw [chosen, he] at h
    rw [← Nat.not_even_iff_odd, matrix_degree _ _ _ (fun e => (ha e).ne), copies_parity]
    by_cases hv : v = u ∨ v = w
    · rw [ite_eq_left hv,Nat.even_add_one] at h
      exact iff_of_true h hv
    · rw [ite_eq_right hv,add_zero] at h
      exact iff_of_false (not_not.mpr h) hv
  · intro S hs hp
    have := h2.conn S hs hp
    simp only [cut, Pi.add_apply, sum_add_distrib] at this
    change 0 < ∑ i ∈ S, ∑ j ∈ Sᶜ, matrix a b M i j
    omega

end Terminal.Hub

open Terminal

/-- Section 8, second inequality in (*). The sink can have arbitrary
degree. Only the first two terminals need degree two. -/
theorem three_terminal_root {s r t : V} (hG : TwoConnected G)
    (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t) (hs : (neigh G s).card = 2)
    (hr : (neigh G r).card = 2) (hsub : ∀ v, v ≠ t → (neigh G v).card ≤ 3) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨E,inst,a,b,f,hb,ha,hd,hle,hc,hl,hu⟩ := orient hG hst hs hsub
  have hloop (e) := (ha e).ne
  obtain ⟨R,hpR,hcov⟩ := reserves a b s t hloop f hd ((hle s).trans hs.le) hc hl hu
  obtain ⟨I,_,p,B,hp,hp1,hB,hm⟩ := parity (Hub.src a) (Hub.dst b s r t)
    (Hub.loopless a b s r t hloop) (Hub.noBridge_add a b s r t hb f hd hl)
  let C (i : I) (e : E) := B i (.inl e)
  let m (i : I) := matrix a b (copies R (C i))
  let D (i : I) (j : Fin 3) := B i (.inr j)
  have havg : ∑ i, p i * (3 * length (m i)) = ∑ e, price R e := by
    simp only [m, matrix_length, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => mean_price p C hp1 (fun d => hm (.inl d)) R e
  have ht (i : I) : (if D i 0 then 1 else 0) + (if D i 1 then 1 else 0) +
      (if D i 2 then 1 else 0) = 2 :=
    Hub.at_hub a b s r t (B i) (hB i none).2
  obtain ⟨k,hk,hprice⟩ := Hub.best_three p D (fun i => length (m i))
    hp hp1 (fun j => hm (.inr j)) ht
  have hreal (i : I) (u w : V) (h : ∀ v, (if s = v ∧ D i 0 then 1 else 0) +
      (if r = v ∧ D i 1 then 1 else 0) + (if t = v ∧ D i 2 then 1 else 0) =
      if v = u ∨ v = w then 1 else 0) : OpenTour G u w (m i) :=
    Hub.realize_open a b s r t ha f hd R
      (fun v hv => Hub.covered a b s r t R hsr ((hle r).trans hr.le) hv (hcov v hv))
      (B i) (hB i) u w h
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
  · rw [Fin.sum_univ_three,havg] at hprice
    linarith

theorem three_terminal {s r t : V} (hG : TwoConnected G) (hd : Subcubic G)
    (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t) (hs : (neigh G s).card = 2)
    (hr : (neigh G r).card = 2) (_ht : (neigh G t).card = 2) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * ((Fintype.card V : ℝ) - 1) :=
  three_terminal_root hG hsr hst hrt hs hr (fun i _ => hd i)

end
end Gap
