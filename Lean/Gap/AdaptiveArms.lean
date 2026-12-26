import Gap.AdaptiveBudget

/-! # Two steps along each distinguished cycle

The first two vertices either lie in a single odd component, costing
two units of excess, or their missing incidences waste two units. The
first alternative costs two even for disconnected kernels. A star cut
would have to separate both endpoints of a retained internal edge.
-/
noncomputable section
namespace Gap.Adaptive.Obstruction
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
variable {J : MGraph} {b d e : J.Edge} {z c : ℕ}
    {I : Type} [Fintype I] {B : Finset ℕ} {O : I → Finset ℕ}

structure Arm (b d e : J.Edge) (z : ℕ) where
  rim : Finset J.Edge
  a : J.Edge
  m : J.Edge
  x : ℕ
  y : ℕ
  start : Joins a z x
  step : Joins m x y
  spare : J.Incident d y
  mem₁ : a ∈ rim
  mem₂ : m ∈ rim
  out₁ : b ∉ rim
  out₂ : d ∉ rim
  out₃ : e ∉ rim
  even : ∀ v, Even (degIn J (· ∈ rim) v)

lemma cross_ends {S : Finset ℕ} (h : Joins b z c) :
    Crosses J S.toList b ↔ (z ∈ S ↔ c ∉ S) := by
  simp only [Crosses,mem_toList]
  rcases h with h|h <;> rw [h]; simp; tauto

lemma slack_swap (B : Finset ℕ) (O : I → Finset ℕ) (b d e f : J.Edge) :
    slack B O b d e f = slack B O b e d f := by
  unfold slack cost
  rw [add_right_comm _ (if f = d then 2 else 0)]

namespace Barrier
variable (A : Barrier J z c d e B O)
include A

lemma swap : Barrier J c z e d B O where
  blocked := A.blocked
  left := A.right
  right := A.left
  enough := A.enough
  odd := A.odd
  verts := A.verts
  outside := A.outside
  unique := A.unique
  together f he hd := A.together f hd he

lemma extra_two (h : Primitive J) (hb : Joins b z c) (P : Arm b d e z)
    (i : I) (hx : P.x ∈ O i) (hy : P.y ∈ O i) : 2 ≤ extra J O i := by
  unfold extra
  rcases A.cuts h i with hh|⟨v,_,hv⟩
  · omega
  have hz := fun h' => A.outside i z h' A.left
  have hc := fun h' => A.outside i c h' A.right
  have ha := hv P.a
  have hm := hv P.m
  have ht := hv b
  rw [cross_ends P.start,incident_ends P.start] at ha
  rw [cross_ends P.step,incident_ends P.step] at hm
  rw [cross_ends hb,incident_ends hb] at ht
  grind

lemma fork (P : Arm b d e z) (hbd : b ≠ d) :
    (∃ i, P.x ∈ O i ∧ P.y ∈ O i) ∨
      2 ≤ slack B O b d e P.a + slack B O b d e d := by
  have ha : P.a ≠ b := ne_of_mem_of_not_mem P.mem₁ P.out₁
  have hm : P.m ≠ d := ne_of_mem_of_not_mem P.mem₂ P.out₂
  have hn : P.m ≠ e := ne_of_mem_of_not_mem P.mem₂ P.out₃
  have hz := A.left
  have hz' := A.zero_occ hz
  have ca : 1 + (if P.x ∈ B then 1 else 0) ≤ cost B d e P.a := by
    unfold cost
    rcases P.start with hh|hh <;> rw [hh] <;> simp only [hz,ite_true] <;> omega
  have cd : 2 + (if P.y ∈ B then 1 else 0) ≤ cost B d e d := by
    unfold cost
    rw [ite_eq_left rfl]
    rcases P.spare with hh|hh <;> rw [hh] <;> omega
  have ua : hits O P.a ≤ occ O P.x := by
    have ht := hits_le O P.a
    rcases P.start with hh|hh <;> rw [hh] at ht <;> simpa [hz'] using ht
  have ud : hits O d ≤ 1 + occ O P.y := by
    have ht := hits_le O d
    have h₁ := A.one_occ (J.ends d).1
    have h₂ := A.one_occ (J.ends d).2
    rcases P.spare with hh|hh <;> rw [hh] at ht <;> omega
  refine or_iff_not_imp_left.mpr fun h => ?_
  unfold slack
  rw [ite_eq_right ha,ite_eq_right (Ne.symm hbd)]
  by_cases hx : P.x ∈ B
  · rw [ite_eq_left hx] at ca
    rw [A.zero_occ hx] at ua
    omega
  by_cases hy : P.y ∈ B
  · rw [ite_eq_left hy] at cd
    rw [A.zero_occ hy] at ud
    omega
  have eq (i) : P.x ∈ O i ↔ P.y ∈ O i := by
    have ht := A.together P.m hm hn
    rcases P.step with hh|hh <;> rw [hh] at ht
    · exact ht hx hy i
    · exact (ht hy hx i).symm
  have none (i) : P.x ∉ O i ∧ P.y ∉ O i := by
    have hn := fun hi => h ⟨i,hi⟩
    have := eq i
    tauto
  rw [no_occ P.x (fun i => (none i).1)] at ua
  rw [no_occ P.y (fun i => (none i).2)] at ud
  omega

lemma forced_cross (hbd : b ≠ d) (i : I) (y : ℕ) (hy : y ∈ O i) (hd : J.Incident d y)
    (h : slack B O b d e d = 0) : Crosses J (O i).toList d := by
  by_contra hn
  simp only [Crosses,mem_toList] at hn
  have he : (J.ends d).1 ∈ O i ∧ (J.ends d).2 ∈ O i := by
    unfold MGraph.Incident at hd
    grind
  have hz : hits O d = 0 := by
    simp only [hits,card_eq_zero,filter_eq_empty_iff,mem_univ,true_implies,Crosses,mem_toList]
    intro j
    have hl : (J.ends d).1 ∈ O j → i = j := A.unique i j _ he.1
    have hr : (J.ends d).2 ∈ O j → i = j := A.unique i j _ he.2
    grind
  unfold slack cost at h
  rw [ite_eq_right (Ne.symm hbd),ite_eq_left rfl,hz] at h
  omega

end Barrier
end Gap.Adaptive.Obstruction
