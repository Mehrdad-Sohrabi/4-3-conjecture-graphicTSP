import Gap.AdaptiveWiring
import Gap.SourceMobileSplit

/-! # A strict two-site gate compatible with simultaneous expansions -/
noncomputable section
namespace Gap.Source.Exterior
open Finset Labelled Accounts Missing Circle.Stem
open scoped Classical
variable {V X D I : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] [Fintype I] {G : SimpleGraph V} {p q : V} {L : Exterior X V D}
    {w : I → ℝ} {B : I → D → Bool} {C : D → Bool}

def port (L : Exterior X V D) (p : V) := (inc L.a L.b L.z).filter fun d => L.site d = p

omit [Fintype V] [Fintype X] in
lemma port_flag (L : Exterior X V D) (C : D → Bool) (p : V) :
    Missing.flag (L.port p) C = true ↔ Odd (L.load C p) := by
  simp [port,flag,load,filter_filter]

omit [Fintype V] [Fintype X] in
lemma port_safe (h : L.Effective p) :
    Safe L.a L.b L.z (fun d => decide (d ∈ L.port p)) := by
  obtain ⟨e,d,u,v,he,hd,te,td,hr⟩ := h
  refine ⟨e,d,u,v,decide_eq_true ?_,decide_eq_false ?_,te,td,hr⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,te.imp And.left And.left⟩,he⟩
  exact fun hh => hd (mem_filter.mp hh).2

def Signal (L : Exterior X V D) (p : V) : Demand D :=
  fun _ _ w B => (∑ i, if Missing.flag (L.port p) (B i) then w i else 0) = 2/3

omit [Fintype V] [Fintype X] in
lemma signal (h : L.Effective p) :
    Mobile L.a L.b L.z (Assessed L.a L.b (L.Signal p)) := by
  intro Y F fy dy ff l r y j hl hb hs
  let T := (L.port p).image j
  let P := fun e => decide (e ∈ T)
  have h₁ : Safe l r y P := hs.safe (port_safe h)
  have h₂ : T ⊆ inc l r y := hs.subset (filter_subset _ _)
  apply Program.before (P:=P) (S:=fun _ _ _ _ => True)
    (Program.free (split_loopless y P hl) (split_bridgeless hl hb h₁) (by intros; trivial))
  intro I _ w C _ he hm _ _ _
  have hh (i) : Missing.flag (L.port p) (fun d => C i (some (j d))) = C i none :=
    (image_flag _ j (fun e => C i (some e))).symm.trans (split_flag _ (he i none) h₂)
  unfold Signal
  exact (sum_congr rfl (fun i _ => if_congr (iff_of_eq (congrArg (· = true) (hh i))) rfl rfl)).trans (hm none)

omit [Fintype X] in
lemma total_load (L : Exterior X V D) (C : D → Bool) :
    ∑ i, L.load C i = chosen L.a L.b C L.z := by
  have he := sum_card_fiberwise_eq_card_filter ((inc L.a L.b L.z).filter (fun d => C d)) univ L.site
  simpa [load,chosen,filter_filter,and_comm] using he

lemma loads (hne : p ≠ q) (ha : ∀ i, Inner p q i → ¬ L.Effective i)
    (hv : ∀ x, Even (chosen L.a L.b C x)) (i : V) :
    Odd (L.load C i) ↔ Missing.flag (L.port p) C = true ∧ (i = p ∨ i = q) := by
  rw [port_flag]
  have hh : Even (∑ i, L.load C i) := by rw [total_load];exact hv _
  have hu : Even (L.load C p) ↔ Even (L.load C q) := by
    rw [← sum_add_sum_compl ({p,q} : Finset V),sum_pair hne,Nat.even_add,Nat.even_add] at hh
    exact hh.mpr (even_sum _ fun v hv' => even_load (ha _ (by
      simpa [Inner] using mem_compl.mp hv')) hv)
  by_cases hip : i = p
  · simp [hip]
  by_cases hiq : i = q
  · simp [hiq,← Nat.not_even_iff_odd,hu]
  simp [hip,hiq,Nat.not_odd_iff_even.mpr (even_load (ha i ⟨hip,hiq⟩) hv)]

lemma two_body (hne : p ≠ q) (ha : ∀ i, Inner p q i → ¬ L.Effective i)
    (hl : Law L.a L.b w B) {m n : V → V → ℕ} (hm : Tour G m) (hn : OpenTour G p q n)
    {c : ℝ} (hc : 3 * length m + (∑ i, if Missing.flag (L.port p) (B i) then w i else 0) *
      (3 * (length n - length m)) ≤ c) : Body G L c I w B := by
  let g (i) := Missing.flag (L.port p) (B i)
  have hs (i) := gate_state hm hn (g i) (L.load (B i)) (loads hne ha (hl.even i))
  refine ⟨fun i => state m n (g i),fun i => ⟨(hs i).1,(hs i).2.1,(hs i).2.2.2⟩,
    fun i => (hs i).2.2.1,?_⟩
  refine le_trans (le_of_eq ?_) hc
  rw [← one_mul (3 * length m),← hl.prob,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold g
  cases hz : Missing.flag (L.port p) (B i) <;> simp [state,hz]; ring

lemma mobile_strict (hne : p ≠ q) (ha : ∀ i, Inner p q i → ¬ L.Effective i)
    (hp : L.Effective p) (hr : Strict G p q) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Body G L (4 * (Fintype.card V : ℝ) - 6))) := by
  apply Mobile.map (signal hp)
  intro I _ w B _ hl hs
  obtain ⟨m,n,hm,hn,hprice⟩ := hr
  apply two_body hne ha hl hm hn
  unfold Signal at hs
  rw [hs]
  linarith

end Gap.Source.Exterior
