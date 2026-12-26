import Gap.Common

/-! # Matching the distributions across a cut (Section 9.1)

The outcomes are pairs with equal interface states. Both original laws
are recovered against every test function, even when a state has zero
mass. In particular, every previously established edge marginal survives.
-/
noncomputable section
namespace Gap
open Finset
open scoped Classical
variable {I J D : Type} [Fintype I] [Fintype J] [DecidableEq D]

def mass (p : I → ℝ) (a : I → D) (d : D) := ∑ i ∈ univ.filter (fun i => a i = d), p i

abbrev Match (a : I → D) (b : J → D) := {e : I × J // a e.1 = b e.2}

namespace Coupling
variable {p : I → ℝ} {q : J → ℝ} {a : I → D} {b : J → D}

def law (p : I → ℝ) (q : J → ℝ) (a : I → D) (b : J → D) (e : Match a b) : ℝ :=
  p e.val.1 * q e.val.2 / mass p a (a e.val.1)

omit [Fintype J] in
theorem nonneg (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (e : Match a b) :
    0 ≤ law p q a b e :=
  div_nonneg (mul_nonneg (hp _) (hq _)) (sum_nonneg fun i _ => hp i)

theorem sum_match (f : I × J → ℝ) :
    (∑ e : Match a b, f e.val) = ∑ i, ∑ j, if a i = b j then f (i,j) else 0 := by
  rw [← sum_subtype (univ.filter fun e : I × J => a e.1 = b e.2) (by simp) f,
      sum_filter,Fintype.sum_prod_type]

theorem left (hp : ∀ i, 0 ≤ p i) (hm : ∀ d, mass p a d = mass q b d)
    (f : I → ℝ) :
    (∑ e : Match a b, law p q a b e * f e.val.1) = ∑ i, p i * f i := by
  unfold law
  rw [sum_match (a:=a) (b:=b) (fun e => p e.1 * q e.2 / mass p a (a e.1) * f e.1)]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [← sum_filter,← sum_mul,← sum_div,← mul_sum]
  have he : (∑ j ∈ univ.filter (fun j => a i = b j), q j) = mass p a (a i) := by
    rw [hm]; simp only [mass,eq_comm]
  rw [he]
  by_cases hi : p i = 0
  · simp [hi]
  have hpos : 0 < mass p a (a i) := lt_of_lt_of_le (lt_of_le_of_ne (hp i) (Ne.symm hi))
    (single_le_sum (fun j _ => hp j) (mem_filter.mpr ⟨mem_univ i,rfl⟩))
  rw [mul_div_cancel_right₀ _ hpos.ne']

theorem right (hq : ∀ j, 0 ≤ q j) (hm : ∀ d, mass p a d = mass q b d)
    (f : J → ℝ) :
    (∑ e : Match a b, law p q a b e * f e.val.2) = ∑ j, q j * f j := by
  let swap : Match a b ≃ Match b a := {
    toFun := fun e => ⟨e.val.swap, e.property.symm⟩
    invFun := fun e => ⟨e.val.swap, e.property.symm⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← left hq (fun d => (hm d).symm) f,← swap.sum_comp]
  apply sum_congr rfl
  intro e _
  change _ = q e.val.2 * p e.val.1 / mass q b (b e.val.2) * f e.val.2
  rw [law,hm,e.property,mul_comm (p _)]

theorem one (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hm : ∀ d, mass p a d = mass q b d) :
    ∑ e, law p q a b e = 1 := by
  simpa [hs] using left hp hm (fun _ => 1)

theorem event_left (hp : ∀ i, 0 ≤ p i) (hm : ∀ d, mass p a d = mass q b d)
    (f : I → Bool) :
    (∑ e : Match a b, if f e.val.1 then law p q a b e else 0) =
      ∑ i, if f i then p i else 0 := by
  simpa [mul_ite] using left hp hm (fun i => if f i then 1 else 0)

theorem event_right (hq : ∀ j, 0 ≤ q j) (hm : ∀ d, mass p a d = mass q b d)
    (f : J → Bool) :
    (∑ e : Match a b, if f e.val.2 then law p q a b e else 0) =
      ∑ j, if f j then q j else 0 := by
  simpa [mul_ite] using right hq hm (fun j => if f j then 1 else 0)


theorem add_cost (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hm : ∀ d, mass p a d = mass q b d) (f : I → ℝ) (g : J → ℝ) :
    ∑ e : Match a b, law p q a b e * (f e.val.1 + g e.val.2) =
      (∑ i, p i * f i) + ∑ j, q j * g j := by
  simp only [mul_add,sum_add_distrib,left hp hm f,right hq hm g]

theorem binary {u : I → Bool} {v : J → Bool}
    (hs : ∑ i, p i = 1) (ht : ∑ j, q j = 1)
    (hu : (∑ i, if u i then p i else 0) = 2/3)
    (hv : (∑ j, if v j then q j else 0) = 2/3) :
    ∀ d, mass p u d = mass q v d := by
  have he : mass p u true = mass q v true := by simpa only [mass,sum_filter] using hu.trans hv.symm
  have hu' : mass p u true + mass p u false = 1 := by
    simpa only [mass,Fintype.sum_bool] using (sum_fiberwise univ u p).trans hs
  have hv' : mass q v true + mass q v false = 1 := by
    simpa only [mass,Fintype.sum_bool] using (sum_fiberwise univ v q).trans ht
  rintro (_|_)
  · linarith
  · exact he

def TwoSpokes (f : Fin 3 → Bool) : Prop :=
  (if f 0 then 1 else 0) + (if f 1 then 1 else 0) + (if f 2 then 1 else 0) = 2

def omitted (f : Fin 3 → Bool) : Fin 3 := if f 0 then if f 1 then 2 else 1 else 0

theorem omitted_iff (f : Fin 3 → Bool) (h : TwoSpokes f) (k : Fin 3) :
    omitted f = k ↔ f k = false := by
  unfold TwoSpokes at h
  fin_cases k <;> cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;>
    norm_num [omitted,h0,h1,h2] at h <;> norm_num [omitted,h0,h1,h2]

theorem third {u : I → Fin 3 → Bool} (hs : ∑ i, p i = 1)
    (hu : ∀ k, (∑ i, if u i k then p i else 0) = 2/3)
    (h : ∀ i, TwoSpokes (u i)) (k : Fin 3) :
    mass p (omitted ∘ u) k = 1/3 := by
  have he : mass p (omitted ∘ u) k + (∑ i, if u i k then p i else 0) = ∑ i, p i := by
    rw [mass,sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply,omitted_iff _ (h i)]
    cases u i k <;> simp
  linarith [hu k]

theorem triple {u : I → Fin 3 → Bool} {v : J → Fin 3 → Bool}
    (hs : ∑ i, p i = 1) (ht : ∑ j, q j = 1)
    (hu : ∀ k, (∑ i, if u i k then p i else 0) = 2/3)
    (hv : ∀ k, (∑ j, if v j k then q j else 0) = 2/3)
    (hu' : ∀ i, TwoSpokes (u i)) (hv' : ∀ j, TwoSpokes (v j)) :
    (∀ d, mass p (omitted ∘ u) d = mass q (omitted ∘ v) d) ∧
      ∀ e : Match (omitted ∘ u) (omitted ∘ v), u e.val.1 = v e.val.2 := by
  refine ⟨fun k => (third hs hu hu' k).trans (third ht hv hv' k).symm,?_⟩
  intro e
  funext k
  have he : omitted (u e.val.1) = omitted (v e.val.2) := e.property
  have ha := omitted_iff _ (hu' e.val.1) k
  have hb := omitted_iff _ (hv' e.val.2) k
  grind

end Coupling
end Gap
