import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Rational perfect-matching residuals on labelled edges

A row is the set of edge labels incident to one vertex, or crossing an odd
cut. Different labels can have the same ends. The algorithm never enumerates
the odd rows. They occur only in oracle specifications and proofs.
-/
namespace Poly.Matching
open Finset
variable {E : Type} [DecidableEq E]

structure System (E : Type) where
  star : Finset E → Prop
  odd : Finset E → Prop
  cover : ∀ e, ∃ C, star C ∧ e ∈ C

structure Point (E : Type) where
  r : E → ℚ
  mass : ℚ

def row (C : Finset E) (r : E → ℚ) : ℚ := ∑ e ∈ C, r e

def bit (M : Finset E) (e : E) : ℚ := if e ∈ M then 1 else 0

def hits (M C : Finset E) := (C ∩ M).card

theorem row_bit (M C : Finset E) : row C (bit M) = (hits M C : ℚ) := by
  simp [row, bit, hits]

theorem hits_le [Fintype E] (M C : Finset E) : hits M C ≤ Fintype.card E :=
  card_le_univ _

structure Perfect (H : System E) (M : Finset E) : Prop where
  star : ∀ C, H.star C → hits M C = 1
  odd : ∀ C, H.odd C → 1 ≤ hits M C

structure Feasible (H : System E) (x : Point E) : Prop where
  mass : 0 ≤ x.mass
  pos : ∀ e, 0 ≤ x.r e
  star : ∀ C, H.star C → row C x.r = x.mass
  odd : ∀ C, H.odd C → x.mass ≤ row C x.r

variable {x : Point E} {H : System E} {C M : Finset E} {t : ℚ}

omit [DecidableEq E] in
theorem Feasible.le_mass (h : Feasible H x) (e : E) : x.r e ≤ x.mass := by
  obtain ⟨C,hc,he⟩ := H.cover e
  rw [← h.star _ hc]
  exact single_le_sum (f:=x.r) (fun i _ => h.pos i) he

def Point.sub (x : Point E) (M : Finset E) (t : ℚ) : Point E :=
  ⟨fun e => x.r e - t * bit M e, x.mass - t⟩

def slack (x : Point E) (C : Finset E) : ℚ := row C x.r - x.mass

theorem row_sub (x : Point E) (M C : Finset E) (t : ℚ) :
    row C (x.sub M t).r = row C x.r - t * (hits M C : ℚ) := by
  simp only [row, Point.sub, sum_sub_distrib, ← mul_sum]
  rw [show ∑ e ∈ C, bit M e = (hits M C : ℚ) from row_bit _ _]

theorem slack_sub (x : Point E) (M C : Finset E) (t : ℚ) :
    slack (x.sub M t) C = slack x C - t * ((hits M C : ℚ) - 1) := by
  unfold slack
  rw [row_sub]
  simp only [Point.sub]
  ring

omit [DecidableEq E] in
theorem Feasible.slack (h : Feasible H x) (hc : H.odd C) : 0 ≤ slack x C :=
  sub_nonneg.mpr (h.odd C hc)

/-- All odd rows remain valid in a successful separation test. -/
def Pass (H : System E) (x : Point E) := ∀ C, H.odd C → 0 ≤ slack x C

def Supported (x : Point E) (M : Finset E) := ∀ e ∈ M, 0 < x.r e

def cap (x : Point E) (M : Finset E) : ℚ :=
  (insert x.mass (M.image x.r)).min' (insert_nonempty _ _)

omit [DecidableEq E] in
theorem cap_mem (x : Point E) (M : Finset E) :
    cap x M = x.mass ∨ ∃ e ∈ M, x.r e = cap x M := by
  have h : cap x M ∈ insert x.mass (M.image x.r) := min'_mem _ _
  simpa only [mem_insert,mem_image] using h

omit [DecidableEq E] in
theorem cap_pos (hp : 0 < x.mass) (hs : Supported x M) : 0 < cap x M := by
  rcases cap_mem x M with h|⟨e,he,h⟩
  · rwa [h]
  rw [← h]
  exact hs e he

omit [DecidableEq E] in
theorem cap_mass (x : Point E) (M : Finset E) : cap x M ≤ x.mass :=
  min'_le _ _ (mem_insert_self _ _)

omit [DecidableEq E] in
theorem cap_edge (x : Point E) {M : Finset E} {e} (he : e ∈ M) : cap x M ≤ x.r e :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ he))

theorem Feasible.sub_pos (h : Feasible H x) (ht : t ≤ cap x M) (e : E) :
    0 ≤ (x.sub M t).r e := by
  by_cases he : e ∈ M
  · simpa [Point.sub,bit,he] using (sub_nonneg.mpr (ht.trans (cap_edge x he)))
  simpa [Point.sub,bit,he] using h.pos e

theorem Feasible.sub (h : Feasible H x) (hm : Perfect H M) (ht : t ≤ cap x M)
    (ho : Pass H (x.sub M t)) : Feasible H (x.sub M t) := by
  refine ⟨sub_nonneg.mpr (ht.trans (cap_mass x M)), h.sub_pos ht, ?_, ?_⟩
  · intro C hc
    rw [row_sub,h.star C hc,hm.star C hc]
    simp [Point.sub]
  exact fun C hc => sub_nonneg.mp (ho C hc)

theorem forced (h : Feasible H x) (hc : H.odd C)
    (hv : slack (x.sub M t) C < 0) (ht : 0 ≤ t) : 1 < hits M C := by
  by_contra! hn
  have hn' : (hits M C : ℚ) ≤ 1 := by exact_mod_cast hn
  rw [slack_sub] at hv
  exact (not_lt_of_ge (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht
    (sub_nonpos.mpr hn')).trans (h.slack hc)))) hv

theorem respected (hm : Perfect H M) (hc : H.odd C) (tight : slack x C = 0)
    (hp : Pass H (x.sub M t)) (ht : 0 < t) : hits M C = 1 := by
  have hh := hp C hc
  rw [slack_sub,tight] at hh
  have hle : (hits M C : ℚ) ≤ 1 := by
    by_contra! hgt
    linarith [mul_pos ht (sub_pos.mpr hgt)]
  exact le_antisymm (by exact_mod_cast hle) (hm.odd C hc)

end Poly.Matching
