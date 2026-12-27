import Gap.SourcePatchPrice

/-! Both crossing labels have the same parity when exterior loads on
the shore are even. Keep the crossing edges and discard its interior. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots Terminal
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}

namespace Patch
variable [DecidableEq E] {j k : E} {x y : ↥Z}

def tip (A B : E → V) (Z : Finset V) (e : E) (x : V) : Prop :=
  (A e = x ∧ B e ∉ Z) ∨ (B e = x ∧ A e ∉ Z)

omit [DecidableEq E] in
lemma external (M : E → ℕ) (hl : ∀ e, A e ≠ B e) {i : V} (hi : i ∉ Z) :
    deg (matrix A B (strip A B Z M)) i = deg (matrix A B M) i := by
  rw [matrix_degree _ _ _ hl,matrix_degree _ _ _ hl]
  apply sum_congr rfl
  intro e he
  have := (mem_filter.mp he).2
  exact ite_eq_right (by grind)

lemma internal (M : E → ℕ) (hl : ∀ e, A e ≠ B e) (i : ↥Z)
    (hcut : crossing A B Z = {j,k}) (hne : j ≠ k)
    (hx : tip A B Z j x.val) (hy : tip A B Z k y.val) :
    deg (matrix A B (strip A B Z M)) i.val =
      (if i = x then M j else 0) + (if i = y then M k else 0) := by
  rw [matrix_degree _ _ _ hl,inc,sum_filter]
  let F (e : E) := if A e = i.val ∨ B e = i.val then strip A B Z M e else 0
  have hs : (∑ e, F e) = ∑ e ∈ ({j,k} : Finset E), F e := by
    symm
    apply sum_subset (subset_univ _)
    intro e _ he
    have h : e ∉ crossing A B Z := by rwa [hcut]
    have ht : A e ∈ Z ↔ B e ∈ Z := by simp [crossing] at h;tauto
    have hi := i.property
    unfold F strip
    split_ifs <;> grind
  have hr (e) (v : ↥Z) (hv : tip A B Z e v.val) :
      F e = if i = v then M e else 0 := by
    have hi := i.property
    have hv' := v.property
    have he : i = v ↔ i.val = v.val := Subtype.ext_iff
    unfold tip at hv
    unfold F strip
    split_ifs <;> grind
  rw [hs,sum_pair hne,hr j x hx,hr k y hy]

omit [DecidableEq E] in
lemma handshaking (M : E → ℕ) (hl : ∀ e, A e ≠ B e) :
    Even (∑ i, deg (matrix A B M) i) := by
  simp only [matrix_degree _ _ _ hl,inc,sum_filter]
  rw [sum_comm]
  apply even_sum
  intro e _
  have h : (univ.filter fun i => A e = i ∨ B e = i) = {A e,B e} := by
    ext i;simp [eq_comm]
  rw [← sum_filter,h,sum_pair (hl e)]
  exact ⟨M e,rfl⟩

omit [DecidableEq E] in
lemma internal_even (M : E → ℕ) (hl : ∀ e, A e ≠ B e)
    (he : ∀ i ∈ Z, Even (deg (matrix A B M) i)) :
    Even (∑ i : ↥Z, deg (matrix A B (strip A B Z M)) i.val) := by
  have h₁ := handshaking M hl
  have h₂ := handshaking (strip A B Z M) hl
  have h₃ : Even (∑ i ∈ Z, deg (matrix A B M) i) := even_sum _ he
  have h₄ : (∑ i ∈ Zᶜ, deg (matrix A B (strip A B Z M)) i) =
      ∑ i ∈ Zᶜ, deg (matrix A B M) i :=
    sum_congr rfl fun _ hi => external M hl (mem_compl.mp hi)
  rw [← sum_add_sum_compl Z,Nat.even_add] at h₁ h₂
  rw [h₄] at h₂
  have ht := h₂.mpr (h₁.mp h₃)
  rw [← sum_attach] at ht
  exact ht

lemma crossing_parity (R : E → Bool) (C : E → Bool) (hl : ∀ e, A e ≠ B e)
    (hcut : crossing A B Z = {j,k}) (hne : j ≠ k)
    (hx : tip A B Z j x.val) (hy : tip A B Z k y.val)
    (he : ∀ i ∈ Z, Even (deg (matrix A B (copies R C)) i)) :
    C j = C k := by
  have h := internal_even (copies R C) hl he
  simp only [fun i => internal (copies R C) hl i hcut hne hx hy,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at h
  cases hj : C j <;> cases hk : C k <;> cases hr : R j <;> cases hs : R k <;>
    simp [copies,hj,hk,hr,hs,Nat.even_iff] at h ⊢

lemma two_loads (R : E → Bool) (C : E → Bool) (hl : ∀ e, A e ≠ B e)
    (hcut : crossing A B Z = {j,k}) (hne : j ≠ k)
    (hx : tip A B Z j x.val) (hy : tip A B Z k y.val) (hxy : x ≠ y)
    (he : ∀ i ∈ Z, Even (deg (matrix A B (copies R C)) i)) (i : ↥Z) :
    Odd (deg (matrix A B (strip A B Z (copies R C))) i.val) ↔
      C j = true ∧ (i = x ∨ i = y) := by
  rw [internal _ hl i hcut hne hx hy]
  have h := crossing_parity R C hl hcut hne hx hy he
  by_cases hi : i = x
  · simp only [hi,ite_true,ite_eq_right hxy,add_zero,true_or,and_true]
    cases hj : C j <;> cases hr : R j <;> simp [copies,hj,hr]
  by_cases hi' : i = y
  · rw [ite_eq_right hi,ite_eq_left hi',zero_add,h]; simp only [hi',or_true,and_true]
    cases hj : C k <;> cases hr : R k <;> simp [copies,hj,hr]
  simp [hi,hi']

end Patch
end Gap.Source

