import Poly.CoupleLaw
import Mathlib.Tactic

/-! Rational observables and exact normalized marginal laws. -/

namespace Poly.Coupling
variable {α β σ : Type}

def weighted (f : α → ℚ) : Rows α → ℚ
  | [] => 0
  | x :: xs => x.mass * f x.value + weighted f xs

def Law.mean (p : Law α) (f : α → ℚ) : ℚ := weighted f p.cells / p.den

@[simp] theorem weighted_nil (f : α → ℚ) : weighted f [] = 0 := rfl

@[simp] theorem weighted_cons (f : α → ℚ) (z : Cell α) (xs : Rows α) :
    weighted f (z :: xs) = z.mass * f z.value + weighted f xs := rfl

theorem weighted_nat (f : α → ℕ) (xs : Rows α) :
    weighted (fun x => (f x : ℚ)) xs = score f xs := by
  induction xs <;> simp_all

theorem Law.mean_nat (p : Law α) (f : α → ℕ) :
    p.mean (fun x => (f x : ℚ)) = (score f p.cells : ℚ) / p.den := by
  rw [Law.mean,weighted_nat]

theorem weighted_add (f g : α → ℚ) (xs : Rows α) :
    weighted (fun x => f x + g x) xs = weighted f xs + weighted g xs := by
  induction xs with
  | nil => simp
  | cons _ _ ih => rw [weighted_cons,ih,weighted_cons,weighted_cons];ring

theorem Law.mean_add (p : Law α) (f g : α → ℚ) :
    p.mean (fun x => f x + g x) = p.mean f + p.mean g := by
  simp only [Law.mean, weighted_add, add_div]

theorem weighted_const (r : ℚ) (xs : Rows α) :
    weighted (fun _ => r) xs = total xs * r := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,add_mul]

theorem Valid.mean_const {p : Law α} (h : Valid p) (r : ℚ) : p.mean (fun _ => r) = r := by
  rw [Law.mean,weighted_const,h.mass,mul_div_cancel_left₀]
  exact_mod_cast h.den_pos.ne'

theorem weighted_congr {f g : α → ℚ} {xs : Rows α}
    (h : ∀ z ∈ xs, f z.value = g z.value) : weighted f xs = weighted g xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    rw [weighted_cons,weighted_cons,h z (by simp),ih (fun w hw => h _ (List.mem_cons_of_mem _ hw))]

theorem Law.mean_congr (p : Law α) {f g : α → ℚ}
    (h : ∀ z ∈ p.cells, f z.value = g z.value) : p.mean f = p.mean g := by
  rw [Law.mean,weighted_congr h,Law.mean]

theorem weighted_mono {f g : α → ℚ} {xs : Rows α}
    (h : ∀ z ∈ xs, f z.value ≤ g z.value) : weighted f xs ≤ weighted g xs := by
  induction xs with
  | nil => exact le_rfl
  | cons z zs ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h z (by simp)) (Nat.cast_nonneg _))
      (ih (fun w hw => h _ (List.mem_cons_of_mem _ hw)))

theorem Law.mean_mono (p : Law α) {f g : α → ℚ}
    (h : ∀ z ∈ p.cells, f z.value ≤ g z.value) : p.mean f ≤ p.mean g :=
  div_le_div_of_nonneg_right (weighted_mono h) (Nat.cast_nonneg _)

theorem weighted_map (xs : Rows α) (f : α → β) (g : β → ℚ) :
    weighted g (xs.map (fun x => ⟨f x.value,x.mass⟩)) =
      weighted (fun a => g (f a)) xs := by
  induction xs <;> simp_all

theorem Law.mean_map (p : Law α) (f : α → β) (g : β → ℚ) :
    (p.map f).mean g = p.mean (fun a => g (f a)) := by
  simp only [Law.mean,Law.map,weighted_map]

theorem weighted_finite [DecidableEq β] (xs : Rows α) (g : α → β) (f : β → ℚ)
    (s : Finset β) (hs : ∀ x ∈ xs, g x.value ∈ s) :
    weighted (fun a => f (g a)) xs =
      ∑ b ∈ s, (score (indicator g b) xs : ℚ) * f b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have he := hs x (by simp)
    rw [weighted_cons,ih (fun z hz => hs _ (List.mem_cons_of_mem _ hz))]
    simp only [score_cons,Nat.cast_add,Nat.cast_mul,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem (g x.value) he]
    · simp [indicator]
    intro b _ hb
    simp [indicator,Ne.symm hb]

theorem weighted_lift {xs : Rows α} {ys : Rows β} {d : ℕ} (g : α → β)
    (h : ∀ f, score (fun a => f (g a)) xs = d * score f ys) (f : β → ℚ) :
    weighted (fun a => f (g a)) xs = d * weighted f ys := by
  classical
  let s := (xs.map (fun x => g x.value)).toFinset ∪ (ys.map Cell.value).toFinset
  have hx : ∀ x ∈ xs, g x.value ∈ s := by
    intro x h
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,h,rfl⟩))
  have hy : ∀ y ∈ ys, id y.value ∈ s := by
    intro y h
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,h,rfl⟩))
  have hh := weighted_finite ys id f s hy
  change weighted f ys = _ at hh
  rw [weighted_finite _ _ _ s hx,hh,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  have h' : score (indicator g b) xs = d * score (indicator id b) ys := h (indicator id b)
  rw [h',Nat.cast_mul,mul_assoc]

variable [DecidableEq σ] {left : α → σ} {right : β → σ} {p : Law α} {q : Law β}

/-- Pushforward probability of a prescribed boundary state. -/
def Law.prob (p : Law α) (left : α → σ) (s : σ) : ℚ :=
  (score (indicator left s) p.cells : ℚ) / p.den

theorem Law.prob_mean (p : Law α) (left : α → σ) (s : σ) :
    p.prob left s = p.mean (fun a => if left a = s then 1 else 0) := by
  rw [Law.prob,← Law.mean_nat]
  simp [indicator]

theorem same_iff_prob (hp : Valid p) (hq : Valid q) :
    Same left right p q ↔ ∀ s, p.prob left s = q.prob right s := by
  have hd : (p.den : ℚ) ≠ 0 := by exact_mod_cast hp.den_pos.ne'
  have he : (q.den : ℚ) ≠ 0 := by exact_mod_cast hq.den_pos.ne'
  unfold Same Law.prob
  apply forall_congr'
  intro s
  rw [div_eq_div_iff hd he,mul_comm (score _ _ : ℚ),mul_comm (score _ _ : ℚ)]
  norm_cast

theorem Certificate.mean_fst (h : Certificate left right p q) (f : α → ℚ) :
    (couple left right p q).mean (fun z => f z.1) = p.mean f := by
  have hd : 0 < p.den * q.den := h.valid.den_pos
  have hq : 0 < q.den := Nat.pos_of_mul_pos_left hd
  rw [Law.mean,weighted_lift Prod.fst h.fst,Law.mean]
  change _ / ((p.den * q.den : ℕ) : ℚ) = _
  rw [Nat.cast_mul]
  field_simp

theorem Certificate.mean_snd (h : Certificate left right p q) (f : β → ℚ) :
    (couple left right p q).mean (fun z => f z.2) = q.mean f := by
  have hd : 0 < p.den * q.den := h.valid.den_pos
  have hp : 0 < p.den := Nat.pos_of_mul_pos_right hd
  rw [Law.mean,weighted_lift Prod.snd h.snd,Law.mean]
  change _ / ((p.den * q.den : ℕ) : ℚ) = _
  rw [Nat.cast_mul]
  field_simp

end Poly.Coupling
