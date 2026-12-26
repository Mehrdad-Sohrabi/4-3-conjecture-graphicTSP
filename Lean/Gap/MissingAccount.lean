import Gap.MissingSplit
import Gap.TerminalRound

/-! # Accounting for protected exits and missing incidences

All prices are in thirds. The ideal charge counts every exit of a
piece, including a reservation already realized at a proxy. The
physical matrix excludes the proxy labels. Its length plus their
separate charge is exactly the ideal charge in each outcome.
-/

namespace Gap.Missing
open Finset Labelled
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {G : SimpleGraph V} {a b : E → V} {P : V → Finset E} {S R H : Finset V}

/-- S is the piece, R consists of the root sink if present, and H
contains the physical sources allowed the extra two thirds. -/
structure Schedule (G : SimpleGraph V) (a b : E → V) (P : V → Finset E)
    (S R H : Finset V) where
  rank : V → ℕ
  reserve : E → Bool
  paid : E → Bool
  roots : R ⊆ S
  free : H ⊆ S
  physical : ∀ e, a e ∈ S → paid e = false → G.Adj (a e) (b e)
  down : ∀ e, a e ∈ S → b e ∈ S → rank (b e) < rank (a e)
  cover : ∀ v ∈ S, v ∉ R → (∃ e ∈ exits a v, reserve e) ∨
    ((P v).Nonempty ∧ P v ⊆ exits a v)
  slots : ∀ v ∈ S, (exits a v).card + ((exits a v).filter (fun e => reserve e)).card ≤
    2 - (if v ∈ R then 2 else 0) + (if v ∈ H then 1 else 0)

namespace Schedule

variable (A : Schedule G a b P S R H)

def actual (e : E) : Bool := decide (a e ∈ S ∧ A.paid e = false)

def count (B : E → Bool) (e : E) : ℕ :=
  if A.actual e then copies A.reserve B e else 0

def matrix (B : E → Bool) := Labelled.matrix a b (A.count B)

def ideal (B : E → Bool) : ℝ :=
  ∑ e ∈ univ.filter (fun e => a e ∈ S), (copies A.reserve B e : ℝ)

def proxy (B : E → Bool) : ℝ :=
  ∑ e ∈ univ.filter (fun e => a e ∈ S ∧ A.paid e), (copies A.reserve B e : ℝ)

def boundary (B : E → Bool) (v : V) : ℕ :=
  ((inc a b v).filter (fun e => A.actual e = false ∧ B e)).card

/-- An outgoing obligation paid elsewhere still serves as an attachment. -/
def Attached (B : E → Bool) : Prop :=
  ∀ T ⊆ S, T.Nonempty → Disjoint T R →
    ∃ v ∈ T, (∃ w ∉ T, 0 < A.matrix B v w) ∨
      (∃ e, a e = v ∧ A.paid e ∧ 0 < copies A.reserve B e)

structure Realized (B : E → Bool) : Prop where
  symm : ∀ i j, A.matrix B i j = A.matrix B j i
  host : ∀ i j, ¬G.Adj i j → A.matrix B i j = 0
  parity : ∀ v, Even (deg (A.matrix B) v + A.boundary B v)
  attach : A.Attached B
  account : length (A.matrix B) + A.proxy B = A.ideal B

theorem account (B : E → Bool) : length (A.matrix B) + A.proxy B = A.ideal B := by
  rw [matrix,matrix_length,proxy,ideal,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hs : a e ∈ S <;> cases hp : A.paid e <;> simp [count,actual,hs,hp]

omit [Fintype V] in
theorem escapes (B : E → Bool) (hb : ∀ v, (P v).Nonempty → ∃ e ∈ P v, B e = true)
    (v : V) (hv : v ∈ S) (hr : v ∉ R) : ∃ e, a e = v ∧ 0 < copies A.reserve B e := by
  rcases A.cover v hv hr with ⟨e,he,he'⟩|⟨hp,hs⟩
  · exact ⟨e,(mem_filter.mp he).2,by cases h : B e <;> simp [copies,h,he']⟩
  obtain ⟨e,he,h⟩ := hb _ hp
  exact ⟨e,(mem_filter.mp (hs he)).2,by simp [copies,h]⟩

theorem realize (hl : ∀ e, a e ≠ b e) (B : E → Bool)
    (he : ∀ v, Even ((inc a b v).filter (fun e => B e)).card)
    (hb : ∀ v, (P v).Nonempty → ∃ e ∈ P v, B e = true) :
    A.Realized B := by
  refine ⟨matrix_symm _ _ _,?_,?_,?_,A.account B⟩
  · intro i j hij
    apply sum_eq_zero
    intro e _
    by_cases hx : A.actual e = true
    · obtain ⟨hs,hp⟩ := of_decide_eq_true hx
      have hadj := A.physical e hs hp
      have hrev := hadj.symm
      split_ifs <;> grind
    · simp [count,hx]
  · intro v
    rw [matrix,matrix_degree _ _ _ hl]
    have hpar : Even (∑ e ∈ inc a b v, copies A.reserve B e) :=
      copies_even _ _ _ (he v)
    have eq : (∑ e ∈ inc a b v, copies A.reserve B e) =
        (∑ e ∈ inc a b v, A.count B e) +
        ∑ e ∈ (inc a b v).filter (fun e => A.actual e = false), copies A.reserve B e := by
      rw [sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      cases h : A.actual e <;> simp [count,h]
    rw [eq,Nat.even_add,Terminal.copies_parity,filter_filter] at hpar
    exact Nat.even_add.mpr hpar
  · intro T hT ht hd
    obtain ⟨v,hv,hmin⟩ := exists_min_image T A.rank ht
    obtain ⟨e,rfl,he⟩ := A.escapes B hb v (hT hv) (disjoint_left.mp hd hv)
    refine ⟨_,hv,?_⟩
    cases hp : A.paid e
    · have ho : b e ∉ T := fun h => (A.down e (hT hv) (hT h)).not_ge (hmin _ h)
      exact Or.inl ⟨_,ho,matrix_uses _ _ _ _ (by simp [count,actual,hT hv,hp,he])⟩
    · exact Or.inr ⟨e,rfl,hp,he⟩

omit [Fintype V] in
theorem local_cost (v : V) (hv : v ∈ S) :
    (∑ e ∈ exits a v, price A.reserve e) ≤
      4 - (if v ∈ R then 4 else 0) + (if v ∈ H then 2 else (0 : ℝ)) := by
  have he : (∑ e ∈ exits a v, price A.reserve e) =
      2 * ((exits a v).card : ℝ) + 2 * (((exits a v).filter (fun e => A.reserve e)).card : ℝ) := by
    rw [card_filter,Nat.cast_sum,mul_sum,show 2 * ((exits a v).card : ℝ) =
      ∑ _e ∈ exits a v, (2 : ℝ) by simp [mul_comm],← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    cases h : A.reserve e <;> norm_num [price,h]
  rw [he]
  have hh := A.slots v hv
  by_cases hr : v ∈ R <;> by_cases hc : v ∈ H <;>
    norm_num [hr,hc] at hh ⊢ <;> first | exact_mod_cast (by omega) | simp [hh.1]

theorem expected [Fintype I] (p : I → ℝ) (B : I → E → Bool)
    (hs : ∑ i, p i = 1) (hm : ∀ e, (∑ i, if B i e then p i else 0) = 2/3) :
    ∑ i, p i * (3 * (length (A.matrix (B i)) + A.proxy (B i))) ≤
      4 * (S.card : ℝ) + 2 * H.card - 4 * R.card := by
  simp_rw [account,ideal,mul_sum]
  rw [sum_comm,sum_congr rfl (fun e _ => mean_price p B hs hm A.reserve e)]
  calc
    _ = ∑ v ∈ S, ∑ e ∈ exits a v, price A.reserve e := by
      simp only [exits,sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun e _ => by simp
    _ ≤ ∑ v ∈ S, (4 - (if v ∈ R then 4 else 0) + (if v ∈ H then 2 else (0 : ℝ))) :=
      sum_le_sum fun v hv => A.local_cost v hv
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← sum_filter,← sum_filter,
        filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr A.roots,
        inter_eq_right.mpr A.free]
      simp
      ring

end Schedule
end
end Gap.Missing
