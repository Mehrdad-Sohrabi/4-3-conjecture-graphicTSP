import Gap.CircleGate

/-!
# Accounting for cycle exits and stems

The lemmas below apply to a common finite law on all bits. They include
the charges for the specified outgoing edges, and they derive the
local tests from selected degree two at the relevant cubic vertices.
-/

noncomputable section
namespace Gap.Circle

open Finset Labelled
variable {q : ℕ} {I : Type} [Fintype I] {p : I → ℝ}
variable {B : I → Fin q → Bool} {h r t b e f : I → Bool}

def reserved (h : Bool) : ℕ := if h then 1 else 2

lemma reserved_spec (h : Bool) : 0 < reserved h ∧ reserved h % 2 = h.toNat := by
  cases h <;> decide

theorem one_exit (hq : 4 ≤ q) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hm : ∀ j, (∑ i, if B i j then p i else 0) = 2 / 3)
    (hh : Marginal p h (2/3)) :
    (∑ i, p i * (length (physical (ordinary (B i))) + reserved (h i))) ≤
      4 * (q:ℝ) / 3 := by
  have he (i : I) : (reserved (h i) : ℝ) = 2 - (h i).toNat := by
    cases h' : h i <;> norm_num [reserved]
  have ho := (ordinary_law hq hp hs hm).2
  simp only [he,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [← sum_mul,hs,marginal_real hh]
  linarith

/-- Two outgoing edges at the same site, paired by a saturated stem. -/
theorem same_site (hq : 4 ≤ q) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hm : ∀ j, (∑ i, if B i j then p i else 0) = 2 / 3)
    (hh : Marginal p h (2/3)) (hr : Marginal p r (2/3))
    (hsat : ∀ i, Saturated (h i) (r i) (t i)) :
    (∀ i, 0 < (h i).toNat + (r i).toNat ∧
      ((h i).toNat + (r i).toNat) % 2 = (t i).toNat) ∧
    (∑ i, p i * (length (physical (ordinary (B i))) +
      (h i).toNat + (r i).toNat)) ≤ 4 * (q:ℝ) / 3 := by
  constructor
  · intro i
    have ht := hsat i
    cases hi : h i <;> cases ri : r i <;> cases ti : t i <;> simp_all [Saturated]
  · have ho := (ordinary_law hq hp hs hm).2
    simp only [mul_add,sum_add_distrib]
    rw [marginal_real hh,marginal_real hr]
    linarith

/-- The saturated two-stem gadget when both bundles of other incidences
are present. A nonempty parity prescription forces the shared bit on. -/
theorem two_stems {k : Fin q} [NeZero q]
    (hq : 4 ≤ q) (hk : 0 < k) (hd : 2 * k.val ≤ q)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hh : Marginal p h (2/3)) (hr : Marginal p r (2/3)) (hb : Marginal p b (2/3))
    (hs₁ : ∀ i, Saturated (h i) (r i) (b i))
    (hs₂ : ∀ i, Saturated (e i) (f i) (b i)) :
    (∀ i, h i ∨ r i) ∧
    (∀ i, ((h i).toNat + (e i).toNat) % 2 = ((r i).toNat + (f i).toNat) % 2 ∧
      ((h i).toNat + (e i).toNat) % 2 = (h i ^^ e i).toNat) ∧
    (∑ i, p i * (length (physical (gate 0 k (h i ^^ e i))) + cash (h i) (r i))) ≤
      4 * (q:ℝ) / 3 := by
  have aux (i : I) : (h i ∨ r i) ∧
      (((h i).toNat + (e i).toNat) % 2 = ((r i).toNat + (f i).toNat) % 2 ∧
        ((h i).toNat + (e i).toNat) % 2 = (h i ^^ e i).toNat) ∧
      ((h i ^^ e i) → b i) := by
    rcases cases_sat (hs₁ i) with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
      rcases cases_sat (hs₂ i) with ⟨h₄,h₅,h₆⟩|⟨h₄,h₅,h₆⟩|⟨h₄,h₅,h₆⟩ <;>
      first | exact (by rw [h₃] at h₆; contradiction) | rw [h₁,h₂,h₃,h₄,h₅]; decide
  have hc : ∀ i, h i ∨ r i := fun i => (aux i).1
  have hd' : 2 * (arc 0 k).card ≤ q := by simpa [arc,hk,Fin.card_Ico] using hd
  exact ⟨hc,fun i => (aux i).2.1,short_law hq hd' hp hs hb hh hr
    (fun i => (aux i).2.2) hc⟩

/-- A stem at an interior site c in the first arc and a subdivision
of a cycle edge on the second arc give exactly the two affine tests. -/
lemma tests_of_saturated {k c j : Fin q} [NeZero q] (hc : 0 < c) (hck : c < k)
    (hj : k ≤ j) {C : Fin q → Bool} {s r t : Bool}
    (ha : Saturated (C c) (C ((finRotate q).symm c)) t)
    (hb : Saturated (C j) r s) : Tests k (zeros C) r (!C j) t := by
  constructor
  · intro ht
    rcases cases_sat ha with ⟨h,_,_⟩|⟨_,h,_⟩|⟨_,_,h⟩
    · exact ⟨c,by simp [leftZeros,zeros,h,hck]⟩
    · have hl := ((finRotate_symm_lt_iff_ne_zero c).mpr hc.ne').trans hck
      exact ⟨(finRotate q).symm c,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,by rw [h]; decide⟩,hl⟩⟩
    · rw [ht] at h
      contradiction
  · intro hz
    exact ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa using hz⟩,hj⟩⟩
  · intro hz
    rcases cases_sat hb with ⟨_,h,_⟩|⟨h,_,_⟩|⟨h,_,_⟩
    · exact h
    · simp [h] at hz
    · simp [h] at hz

/-- Two exits with a third effective site. The first arc is [0,k),
and its interior contains c. -/
theorem third_site {k c j : Fin q} [NeZero q] (hq : 4 ≤ q)
    (hc : 0 < c) (hck : c < k) (hj : k ≤ j)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hm : ∀ a, (∑ i, if B i a then p i else 0) = 2 / 3)
    (hh : Marginal p h (2/3)) (hr : Marginal p r (2/3)) (ht : Marginal p t (2/3))
    (ha : ∀ i, Saturated (B i c) (B i ((finRotate q).symm c)) (t i))
    (hb : ∀ i, Saturated (B i j) (r i) (b i)) :
    (∀ i, Reaches k (internal k (B i) (h i) (r i)) (h i) (r i) ∧
      Matches (B i) (internal k (B i) (h i) (r i))) ∧
    (∑ i, p i * (length (physical (internal k (B i) (h i) (r i))) + cash (h i) (r i))) ≤
      4 * (q:ℝ) / 3 :=
  two_exit_law hq hp hs hm hh hr (missing_bit (b:=fun i => B i j) hs (hm j)) ht
    (fun i => tests_of_saturated hc hck hj (ha i) (hb i))

end Gap.Circle
