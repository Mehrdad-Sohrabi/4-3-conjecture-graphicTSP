import Gap.SourcePatchState

/-! Charge exactly the retained labels of the order and the chosen
two-terminal realization, then pass to the original exterior law. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots Terminal Missing
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}

namespace Patch
variable [DecidableEq E] {j k : E} {x y : ↥Z} {I : Type} [Fintype I]

omit [DecidableEq E] in
lemma retained_mean (R : E → Bool) (w : I → ℝ) (C : I → E → Bool)
    (hw : ∑ i, w i = 1)
    (hm : ∀ e, (∑ i, if C i e then w i else 0) = 2/3) :
    (∑ i, w i * (3 * length (matrix A B (strip A B Z (copies R (C i)))))) =
      ∑ e, fees A B Z R e := by
  simp only [matrix_length,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases hc : A e ∈ Z ∧ B e ∈ Z
  · simp [strip,fees,hc]
  simpa only [strip,fees,ite_eq_right hc] using mean_price w C hw hm R e

lemma state_mean {m n : ↥Z → ↥Z → ℕ} (hl : length m + 2 * length n ≤ 4 * (Z.card : ℝ) - 6)
    (w : I → ℝ) (C : I → Bool) (hw : ∑ i, w i = 1)
    (hm : (∑ i, if C i then w i else 0) = 2/3) :
    (∑ i, w i * (3 * length (Blocks.extend (Missing.state m n (C i))))) ≤ 4 * (Z.card : ℝ) - 6 := by
  have h₁ : (∑ i, w i * (3 * length (Blocks.extend (Missing.state m n (C i))))) =
      (∑ i, w i) * (3 * length m) + (∑ i, if C i then w i else 0) * (3 * (length n - length m)) := by
    rw [sum_mul,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases C i <;> simp [cost_in,Missing.state];ring
  rw [h₁,hw,hm]
  linarith

def Conditional (G : SimpleGraph V) (L : Exterior X V D) (p a : V) (d e : D) (Z : Finset V) :
    Demand D :=
  fun I _ w C => (∀ i, ∀ v ∈ Z, Even (L.load (C i) v)) →
    ∃ M : I → V → V → ℕ,
      (∀ i, TwoOutcome G L p a d (C i) (M i)) ∧
      (∑ i, w i * (length (M i) + Circle.reserved (C i e) + (C i d).toNat)) ≤
        4 * (Fintype.card V : ℝ) / 3

theorem law (h : Patch G L p a c d Z A B f)
    (hj : A j ∈ Z) (hj' : B j ∉ Z) (hlow : ∀ i ∈ Z, f (A j) ≤ f i)
    (hcut : crossing A B Z = {j,k}) (hne : j ≠ k)
    (hx : tip A B Z j x.val) (hy : tip A B Z k y.val) (hxy : x ≠ y)
    (hs : Strict (Blocks.part G Z) x y) (e : D) :
    Program L.a L.b L.z (Conditional G L p a d e Z) := by
  apply Program.install L A B (Uniform.reach h.connected) (targets A Z c a) (mark A Z c a d)
    (by intros;by_cases hc : c ∈ Z <;> simp [targets,hc,twoPairs,pairs])
    (h.expanded_loopless L) (h.expanded_safe L) h.safe_pairs h.count
  intro I inst w C _ h₂ h₃ h₄ he
  obtain ⟨m,n,hm,hn,hl⟩ := hs
  rw [Fintype.card_coe] at hl
  let R := reserve A Z c a j
  let U := fun i => C i ∘ (inr : E → D ⊕ E)
  let W := fun i => Blocks.extend (Missing.state m n (C i (inr j)))
  let M := fun i => matrix A B (strip A B Z (copies R (U i)))
  refine ⟨fun i => W i + M i,fun i => h.realization _ (h₃ i) hj hj' hlow hcut hne hx hy hxy
    (he i) hm hn,?_⟩
  have hm' : (∑ i, w i * (3 * length (M i))) ≤ 4 * ((Fintype.card V : ℝ) - Z.card) :=
    (retained_mean R w U h₂ (fun e => h₄ (inr e))).le.trans (h.budget hj hj' hne hcut)
  have hw : (∑ i, w i * (3 * length (W i))) ≤ 4 * (Z.card : ℝ) - 6 :=
    state_mean hl w _ h₂ (h₄ (inr j))
  have he' := mean_reserved h₂ (h₄ (inl e))
  have hd : (∑ i, w i * ((C i (inl d)).toNat : ℝ)) = 2/3 := by
    refine Eq.trans ?_ (h₄ (inl d))
    exact sum_congr rfl fun i _ => by cases C i (inl d) <;> simp
  simp_rw [mul_left_comm (w _) 3,← mul_sum] at hm' hw he'
  simp only [Function.comp_apply,sum_length,mul_add,sum_add_distrib]
  linarith

theorem mobile (h : Patch G L p a c d Z A B f)
    (hj : A j ∈ Z) (hj' : B j ∉ Z) (hlow : ∀ i ∈ Z, f (A j) ≤ f i)
    (hcut : crossing A B Z = {j,k}) (hne : j ≠ k)
    (hx : tip A B Z j x.val) (hy : tip A B Z k y.val) (hxy : x ≠ y)
    (hs : Strict (Blocks.part G Z) x y) (e : D) (ha : ∀ v ∈ Z, ¬L.Effective v) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Quote G L p a d e)) := by
  intro Y F fy dy ff l r z t hl hb hst
  have hr : Relay L l r z t := ⟨hst,hl,hb⟩
  have hr' : Patch G (hr.network p) p a c (t d) Z A B f :=
    ⟨h.toPlan,h.outside,h.other,h.ne,hr.exit h.exit,fun hn => hr.effective (h.active hn),h.thin⟩
  apply Program.map (hr'.law hj hj' hlow hcut hne hx hy hxy hs (t e))
  intro I _ w C _ _ _ hm hw hlaw
  have hh (i) (v) (hv : v ∈ Z) : Even ((hr.network p).load (C i) v) := by
    rw [← hr.load _ p]
    exact Exterior.even_load (ha _ hv) (hlaw.even i)
  obtain ⟨M,hM,hfee⟩ := hm hh
  apply hr.quote _ _ _ _ hw hlaw
  refine ⟨true,false,M,?_,?_,?_,?_⟩
  · simp
  · simp
  · intro i
    have h₁ := hM i
    refine ⟨h₁.symm,h₁.supp,?_,h₁.parity,h₁.external,h₁.saturation⟩
    intro S hs' hp' ha'
    exact h₁.connected S hs' (fun hi => by have := (hp' hi).1;contradiction) (fun hi => (ha' hi).2)
  exact hfee

end Patch
end Gap.Source

