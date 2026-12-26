import Gap.EarPattern

/-! # An internal three-site realization in the common law -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Labelled Missing Accounts Contraction Assembly Circle
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  (X : Wiring M G) {k : Member M} (W : Wheel G k) {a b c : Fin (fiber k).card}

structure InternalState (k : Member M) (B : X.Wire → Bool) (m : Piece ↥(fiber k)) : Prop where
  draw : Draw (Wheel.localGraph G k) m
  parity : ∀ v : ↥(fiber k), Even (deg m v + marks X.a X.b (fiber k) B v.val)

lemma three_state (B : X.Wire → Bool) (hb : ∀ v, Even ((inc X.a X.b v).filter fun e => B e).card)
    (hs : X.activeSet W = {a,b,c}) (hab : a < b) (hbc : b < c) :
    ∃ m, X.InternalState k B m ∧ length m ≤
      (fiber k).card - (2 : ℝ) + (if X.mark W B a then 0 else ((arc b c).card : ℝ)) +
      (if X.mark W B b then 0 else ((arc c a).card : ℝ)) +
      (if X.mark W B c then 0 else ((arc a b).card : ℝ)) := by
  let : NeZero (fiber k).card := ⟨by have := W.large;omega⟩
  rcases X.trichotomy W B hb hs hab hbc with hh|⟨ha,hb',hc⟩
  · obtain ⟨hcon,hdeg⟩ := three_sites hab hbc hh
    have hdraw := lift_draw _ _ (W.cycle_draw _ hcon)
    refine ⟨_,⟨hdraw,?_⟩,?_⟩
    · intro v
      obtain ⟨x,rfl⟩ := W.atPos.surjective v
      rw [relabel_degree,Equiv.symm_apply_apply,Nat.even_add]
      have eq := X.odd_pattern W B hb hs x
      change Even _ ↔ Even (marks X.a X.b (fiber k) B (W.point x))
      rw [← not_iff_not,Nat.not_even_iff_odd,Nat.not_even_iff_odd,eq,Nat.odd_iff,hdeg x]
      split <;> simp_all only [zero_ne_one]
    rw [relabel_length,ports_cost hh]
  obtain ⟨m,hm,hl⟩ := W.closed_state
  refine ⟨m,⟨⟨hm.symm,hm.supp,hm.conn⟩,?_⟩,?_⟩
  · intro v
    apply (hm.even v).add
    obtain ⟨x,rfl⟩ := W.atPos.surjective v
    change Even (marks X.a X.b (fiber k) B (W.point x))
    rw [← not_not (a:=Even _),Nat.not_even_iff_odd,X.odd_pattern W B hb hs x]
    simp [ha,hb',hc]
  simp only [hl,ha,hb',hc,Bool.false_eq_true,ite_false]
  have h : ((arc a b).card:ℝ) + (arc b c).card + (arc c a).card = (fiber k).card := by
    exact_mod_cast arc_total hab hbc
  have hq : (4:ℝ) ≤ (fiber k).card := by exact_mod_cast W.large
  linarith

lemma three_price (hs : (X.activeSet W).card = 3) {I : Type} [Fintype I] (p : I → ℝ)
    (B : I → X.Wire → Bool) (hw : SiteLaw X.a X.b (fiber k) p B)
    (he : Equipped (X.requestAt k) (fiber k) p B) :
    ∃ m : I → Piece ↥(fiber k), (∀ i, X.InternalState k (B i) (m i)) ∧
      (∑ i, p i * (3 * length (m i))) ≤ base k - 6 := by
  obtain ⟨a,b,c,hab,hbc,hh⟩ := ordered_triple hs
  have ha := X.mark_law W he (x:=a) (by rw [hh];simp)
  have hb := X.mark_law W he (x:=b) (by rw [hh];simp)
  have hc := X.mark_law W he (x:=c) (by rw [hh];simp)
  choose m hm hl using fun i => X.three_state W (B i) (hw.even i) hh hab hbc
  refine ⟨m,hm,?_⟩
  have h : ((arc a b).card:ℝ) + (arc b c).card + (arc c a).card = (fiber k).card := by
    exact_mod_cast arc_total hab hbc
  have hsum := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (hl i) (hw.pos i))
  simp only [mul_add,sum_add_distrib] at hsum
  rw [unused_mean hw.prob ha,unused_mean hw.prob hb,unused_mean hw.prob hc,← sum_mul,hw.prob] at hsum
  simp_rw [mul_left_comm (p _) (3:ℝ)]
  rw [← mul_sum,base]
  linarith

lemma three_pay (hs : (X.activeSet W).card = 3) (ho : X.Down k)
    (hn : (X.outs k).Nonempty) : X.pay k (base k - 6 + (2 * ((X.outs k).card : ℝ) + 2)) := by
  obtain ⟨r,hr,hprice⟩ := X.reserve hn
  refine ⟨_,X.bundle k,?_⟩
  intro I inst p B hw he
  obtain ⟨m,hm,hl⟩ := X.three_price W hs p B hw he
  refine ⟨fun i => Accounts.append X.a X.b (fiber k) r (B i) (m i),?_,?_⟩
  · intro i
    have h := hm i
    exact append_local X.physical ho hr h.draw.symm h.draw.supp h.parity h.draw.cuts
  rw [append_price hw m]
  exact add_le_add hl hprice.le

lemma odd_pay (ht : Three W.rim) (ho : X.Down k) (hn : (X.outs k).Nonempty) :
    X.pay k (base k - 5 + (2 * ((X.outs k).card : ℝ) + 2)) := by
  rcases (X.active_bound W ht).eq_or_lt with h|h
  · exact GateCan.mono (X.three_pay W h ho hn) (by linarith)
  exact X.few_active W (by omega) ho hn ht.1

end Gap.Ear.Wiring
