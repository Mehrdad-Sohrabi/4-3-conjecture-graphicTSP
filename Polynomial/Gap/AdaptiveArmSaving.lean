import Gap.AdaptiveArmOrder

/-! # The full two-unit saving for an arm joining consecutive corners -/
noncomputable section
namespace Gap.Adaptive
open Finset Labelled Terminal Source Slots Shore
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G H : SimpleGraph V}
    {p x : V} {r : ℕ → V} {k : ℕ} {A B : E → V} {f : V → ℕ} {R : E → Bool}

namespace ArmPath
variable (h : ArmPath H p x r k) (plan : Source.Plan H x p A B f)
    (hle : ∀ v, (inc A B v).card ≤ (neigh H v).card)

include h plan hle in
lemma doubled (hinj : ∀ d e, A d = A e → B d = B e → d = e)
    (ex : ∀ i < k, ∃ e, A e = r (i+1) ∧ B e = r i)
    (hcov : ∀ v, v ≠ p → Covered (aug A p) (aug B x) (aug R false) v)
    (C : Option E → Bool)
    (hC : ∀ v, Even ((inc (aug A p) (aug B x) v).filter (fun e => C e)).card)
    {e : E} (he : A e = r 1) (hf : B e = r 0) (ho : C (some e) = false) :
    ∀ i < k, 2 ≤ matrix A B (copies R (fun e => C (some e))) (r i) (r (i+1)) := by
  have off (i) (hi : i < k) : ∃ d, A d = r (i+1) ∧ B d = r i ∧ C (some d) = false := by
    induction i with
    | zero => exact ⟨e,he,hf,ho⟩
    | succ i ih =>
      obtain ⟨g,hg,_,hg'⟩ := ih (by omega)
      obtain ⟨d,hd,hb⟩ := ex _ hi
      exact ⟨d,hd,hb,h.missing hle C hC (by omega) hg hb hg'⟩
  intro i hi
  obtain ⟨d,hd,hb,ho⟩ := off _ hi
  have hr := reserved h plan hle hcov hi hd
  rw [matrix_symm,← hd,← hb,plan.single hinj]
  simp [copies,hr,ho]

include h in
lemma solve (hd : Subcubic G) (hne : p ≠ x) (hred : Reduced G H p x)
    (hadj : G.Adj p (r k)) :
    ∃ a o, Tour G a ∧ OpenTour G p x o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨hsub,hc,_,hx⟩ := hred
  have hsub' := Shore.down hd hsub
  have hg := nonseparable hc hsub'
  have hn : 3 ≤ Fintype.card V := by
    have := card_lt_univ_of_notMem (s:=neigh H x) (x:=x) (by simp)
    omega
  obtain ⟨f,hf,hdn,hu⟩ := Terminal.st hg hne.symm (card_pos.mp (by omega))
  obtain ⟨E,inst,A,B,adj,hb,lt,hle,down,up,hinj,_⟩ := Slice.edge_order hg hn hf hdn
  have plan : Source.Plan H x p A B f := by
    refine ⟨hne.symm,adj,hb,lt,(hle x).trans hx.le,fun i => (hle i).trans (hsub' i),down,?_⟩
    intro i hi hi'
    obtain ⟨j,hj,hij⟩ := hu i hi hi'
    obtain ⟨e,he,_⟩ := up _ _ hj hij
    exact ⟨e,he⟩
  have hl (e) : aug A p e ≠ aug B x e := by
    cases e with
    | none => exact hne
    | some e => exact (adj e).ne
  obtain ⟨R,hpR,hcov⟩ := reserves A B x p plan.loopless f lt plan.source
    (fun i _ => plan.degrees i) down plan.up
  obtain ⟨I,instI,w,C,hw,h₁,hC,hm⟩ := parity (aug A p) (aug B x) hl
    (noBridge_add A B x p hb f lt down)
  let D := fun i e => C i (some e)
  let m := fun i => matrix A B (copies R (D i))
  let bit := fun i => C i none
  have hex := labels h plan hle hf up
  obtain ⟨e,he,he'⟩ := hex 0 (by have := h.long;omega)
  have old (i) : (bit i = false → Tour G (m i)) ∧ (bit i = true → OpenTour G x p (m i)) :=
    Terminal.realize A B x p (fun e => hsub (adj e)) f lt R hcov _ (hC i)
  have result (i) : ∃ n, (bit i = false → Tour G n) ∧ (bit i = true → OpenTour G x p n) ∧
      3 * length n ≤ 3 * length (m i) - (if C i (some e) then 0 else 6) := by
    cases ht : C i (some e) with
    | true => exact ⟨m i,(old i).1,(old i).2,by simp⟩
    | false =>
      have hh := doubled h plan hle hinj hex hcov _ (fun v => (hC i v).1) he he' ht
      obtain ⟨n,ha,ho,hl⟩ := Arm.replace h.simple (show G.Adj (r 0) (r k) by rw [h.first];exact hadj)
        hh (bit i) (s:=x) (t:=p) (old i).1 (old i).2
      have hc : (3 : ℝ) ≤ k := by exact_mod_cast h.long
      change length n + k = length (m i) + 1 at hl
      exact ⟨n,ha,ho,by norm_num;linarith⟩
  choose N ha ho hprice using result
  have hmean : (∑ i, w i * (3 * length (m i))) ≤ 4 * ((Fintype.card V : ℝ) - 1) := by
    simp only [m,matrix_length,mul_sum]
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun e _ =>
      mean_price w D h₁ (fun q => hm (some q)) R e)) hpR
  have hsave : (∑ i, w i * (if C i (some e) then 0 else 6)) = 2 := by
    have hh : (∑ i, w i * (if C i (some e) then 0 else 6)) =
        (∑ i, w i) * 6 - (∑ i, if C i (some e) then w i else 0) * 6 := by
      rw [sum_mul,sum_mul,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by cases C i (some e) <;> simp
    rw [hh,hm,h₁];norm_num
  obtain ⟨u,v,hu,hv,hcost⟩ := best_states w bit (fun i => length (N i)) hw h₁ (hm none)
  have hle := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hprice i) (hw i)
  simp only [mul_sub,sum_sub_distrib] at hle
  exact ⟨N u,N v,ha u hu,Network.switch (ho v hv),by linarith⟩

end ArmPath
end Gap.Adaptive
