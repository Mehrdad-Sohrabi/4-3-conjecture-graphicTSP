import Gap.Minimal
import Gap.BipolarBound

/-!
# Tight cut equations on an extreme support

Only the coordinates strictly between zero and one are variables.
Keep the active vertex degrees as separate rows and count the number
of further cut equations needed for injectivity on those variables.
-/
noncomputable section
namespace Gap.Tight
open Finset Filter Topology
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {x d : V → V → ℝ}

def Direction (x d : V → V → ℝ) : Prop :=
  (∀ i j, d i j = d j i) ∧ (∀ i j, ¬ Frac (x i j) → d i j = 0)

def Determines (x : V → V → ℝ) (B : Finset (Finset V)) : Prop :=
  ∀ d, Direction x d → (∀ i, deg x i = 2 → deg d i = 0) →
    (∀ S ∈ B, cut d S = 0) → d = 0

def active (x : V → V → ℝ) : Finset V :=
  univ.filter fun i => deg x i = 2 ∧ (fracRow x i).Nonempty

private lemma keep_le {a b c : ℝ} (h : a ≤ b) (he : a = b → c = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, a + t * c ≤ b := by
  rcases h.eq_or_lt with heq | hlt
  · exact Eventually.of_forall fun t => by simp [he heq, heq]
  have ht : Tendsto (fun t : ℝ => a + t * c) (𝓝 0) (𝓝 a) := by
    simpa using (show Continuous (fun t : ℝ => a + t * c) by fun_prop).continuousAt
      (x := (0 : ℝ)) |>.tendsto
  exact (ht.eventually (eventually_lt_nhds hlt)).mono fun _ ht' => ht'.le

private lemma keep_ge {a b c : ℝ} (h : b ≤ a) (he : a = b → c = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, b ≤ a + t * c := by
  filter_upwards [keep_le (c := -c) (neg_le_neg h) (fun e => neg_eq_zero.mpr (he (neg_inj.mp e)))]
    with t ht
  linarith

private def shift (x d : V → V → ℝ) (t : ℝ) (i j : V) := x i j + t * d i j

private lemma nearby (hx : Feasible G x) (hc : Capped x) (hd : Direction x d)
    (ht : ∀ S : Finset V, cut x S = 2 → cut d S = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, Feasible G (shift x d t) ∧ Capped (shift x d t) := by
  have box : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, 0 ≤ shift x d t i j ∧ shift x d t i j ≤ 1 := by
    simp only [eventually_all]
    intro i j
    exact (keep_ge (hx.nonneg i j) (fun h => hd.2 i j (by simp [Frac,h]))).and
      (keep_le (hc i j) (fun h => hd.2 i j (by simp [Frac,h])))
  have cuts : ∀ᶠ t : ℝ in 𝓝 0, ∀ S : Finset V, S.Nonempty → S ≠ univ →
      2 ≤ cut (shift x d t) S := by
    simp only [eventually_all]
    intro S hs hp
    filter_upwards [keep_ge (hx.cuts S hs hp) (ht S)] with t h
    simpa only [cut,shift,sum_add_distrib,mul_sum] using h
  filter_upwards [box,cuts] with t ht' hc'
  refine ⟨⟨?_,fun i j => (ht' i j).1,?_,hc'⟩,fun i j => (ht' i j).2⟩
  · intro i j
    rw [shift,shift,hx.symm i j,hd.1 i j]
  · intro i j hij
    have h := hx.supp i j hij
    simp [shift,hd.2 i j (by simp [Frac,h]),h]

theorem rigid (hx : Feasible G x) (hc : Capped x) (he : Essential G x)
    (hd : Direction x d) (ht : ∀ S : Finset V, cut x S = 2 → cut d S = 0) : d = 0 := by
  have hf := nearby hx hc hd ht
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => -t) by fun_prop).continuousAt (x := (0 : ℝ)) |>.tendsto
  obtain ⟨t,⟨⟨h₁,h₂⟩,h₃,h₄⟩,hp⟩ := (((hf.and (hneg.eventually hf)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and eventually_mem_nhdsWithin).exists
  have hh := he.extreme _ _ h₁ h₂ h₃ h₄ (fun i j => by unfold shift;ring)
  funext i j
  have he' := congrFun (congrFun hh i) j
  change x i j + t * d i j = x i j + -t * d i j at he'
  exact (mul_eq_zero.mp (by linarith only [he'] : t * d i j = 0)).resolve_left
    (ne_of_gt (show 0 < t from hp))

/-- A family of cut rows, together with active singleton rows, bounds
the number of fractional edges. The chosen rows need not be independent. -/
theorem rank {B : Finset (Finset V)} (hx : Feasible G x) (h : Determines x B) :
    (∑ i, (fracRow x i).card) ≤ 2 * ((active x).card + B.card) := by
  let A : (V → V → ℝ) →ₗ[ℝ] ((↥(active x) ⊕ ↥B) → ℝ) := {
    toFun := fun d => Sum.elim (fun i => deg d i.val) (fun S => cut d S.val)
    map_add' := by
      intro d e
      funext p
      cases p <;> simp [deg,cut,sum_add_distrib]
    map_smul' := by
      intro c d
      funext p
      cases p <;> simp [deg,cut,mul_sum] }
  have hinj : ∀ d, (∀ i j, d i j = d j i) → (∀ i j, ¬ Frac (x i j) → d i j = 0) →
      A d = 0 → d = 0 := by
    intro d hs hf hz
    apply h d ⟨hs,hf⟩ _ (fun S hS => congrFun hz (.inr ⟨S,hS⟩))
    intro i hi
    by_cases hm : (fracRow x i).Nonempty
    · exact congrFun hz (.inl ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hm⟩⟩)
    · rw [Incidence.restrict_row hf,not_nonempty_iff_eq_empty.mp hm,sum_empty]
  simpa using fractional_rank_bound hx.symm (fun i => hx.supp i i (by simp)) A hinj

end Gap.Tight
