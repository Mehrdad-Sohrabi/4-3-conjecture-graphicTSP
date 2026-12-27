import Gap.ArmOrder

/-! # The strict bound from an arm joining consecutive corners

The only structural input is a chain in the reduced graph and the edge
joining its ends in the original graph. No law, order or decomposition
is assumed. As in the basic bound, the sink degree is unrestricted.
-/
noncomputable section
namespace Gap.Arm
open Finset Labelled Terminal Slots
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {H G : SimpleGraph V}
  {s t : V} {r : ℕ → V} {k : ℕ}

theorem strict (hH : TwoConnected H) (hle : H ≤ G) (hst : s ≠ t)
    (hs : (neigh H s).card = 2) (hd : ∀ v, v ≠ t → (neigh H v).card ≤ 3)
    (P : Chain H s t r k) (hk : 3 ≤ k) (ha : G.Adj (r 0) (r k)) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨E,instE,a,b,f,hb,hadj,hdrop,hi,hc,hdown,hup⟩ := orient hH hst hs hd
  obtain ⟨R,hcost,hcov⟩ := reserves a b s t (fun e => (hadj e).ne) f hdrop
    ((hi s).trans hs.le) hc hdown hup
  have O : Order H s t a b f R := ⟨hadj,hdrop,hi,hdown,hup,hcov⟩
  obtain ⟨e,he⟩ := arm_edges P O (by omega)
  have hl (d : Option E) : aug a t d ≠ aug b s d := by
    cases d with
    | none => exact hst.symm
    | some d => exact (hadj d).ne
  obtain ⟨I,inst,p,B,hp,hp1,hB,hm⟩ := parity (aug a t) (aug b s) hl
    (noBridge_add a b s t hb f hdrop hdown)
  let C (i : I) (d : E) := B i (some d)
  let m (i : I) := matrix a b (copies R (C i))
  have havg : ∑ i, p i * (3 * length (m i)) = ∑ d, price R d := by
    simp only [m, matrix_length, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => mean_price p C hp1 (fun z => hm (some z)) R d
  have improve (i : I) : ∃ n, (B i none = false → Tour G n) ∧
      (B i none = true → OpenTour G s t n) ∧
      length n + (if B i (some (e 0)) then 0 else 2) ≤ length (m i) := by
    have hu := realize a b s t (fun d => hle (hadj d)) f hdrop R hcov (B i) (hB i)
    cases h : B i (some (e 0)) with
    | true => exact ⟨_,hu.1,hu.2,by simp [m,C]⟩
    | false =>
      have hx := doubled P O e he (B i) (fun v => (hB i v).1) h
      obtain ⟨n,hn,ho,hlen⟩ := replace P.simple ha hx (B i none) hu.1 hu.2
      change length n + k = length (m i) + 1 at hlen
      refine ⟨n,hn,ho,?_⟩
      simp only [Bool.false_eq_true,ite_false]
      linarith [(show (3:ℝ) ≤ k by exact_mod_cast hk)]
  choose n hn ho hh using improve
  obtain ⟨c,o,hc',ho',hprice⟩ := best_states p (fun i => B i none) (fun i => length (n i))
    hp hp1 (hm none)
  refine ⟨_,_,hn c hc',ho o ho',hprice.trans ?_⟩
  have hi' (i) : p i * (3 * length (n i)) ≤
      p i * (3 * length (m i)) - 6 * p i + 6 * (if B i (some (e 0)) then p i else 0) := by
    have h := mul_le_mul_of_nonneg_left (hh i) (hp i)
    split_ifs at * <;> linarith
  have ht := sum_le_sum (s := univ) (fun i _ => hi' i)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hm,hp1,havg] at ht
  linarith

end Gap.Arm
