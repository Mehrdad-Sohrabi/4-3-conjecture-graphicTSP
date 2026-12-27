import Poly.MarkRegister

/-! # Exact price of the computed requests for an oriented piece

A used safe pair gives an attachment for free. At a remaining nonempty
site, reserve one exit for two additional units. All reservations are
proof data. The table of safe pairs is the actual machine output.
-/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a b : E → Fin n}
    {G : MGraph} {v i j : Fin n} {e f : E} {U : Finset E} {s : List ℕ} {r : Rows}

open Poly.Outer.Direct
variable {S R H : Finset (Fin n)} {P : Fin n → Finset E} {A B : E → Fin n}
    {M : SimpleGraph (Fin n)} {rank : Fin n → ℕ}


noncomputable section

def units (U T : Finset E) := U.card + if U = ∅ ∨ T.Nonempty then 0 else 1

def bill (S : Finset (Fin n)) (a : E → Fin n) (P : Fin n → Finset E) :=
  ∑ v ∈ S, units (exits a v) (P v)

omit [Fintype E] in
theorem one_charge (u T : Finset E) :
    ∃ Q : Finset E, Q ⊆ u ∧ (u ≠ ∅ → ¬T.Nonempty → Q.Nonempty) ∧ u.card + Q.card = units u T := by
  by_cases h : u = ∅ ∨ T.Nonempty
  · exact ⟨∅,empty_subset _,fun hn ht => (h.elim hn ht).elim,by simp [units,h]⟩
  obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp (mt Or.inl h)
  exact ⟨{e},singleton_subset_iff.mpr he,fun _ _ => singleton_nonempty _,by simp [units,h]⟩

theorem reserved_cost (S : Finset (Fin n)) (a : E → Fin n) (P : Fin n → Finset E) :
    ∃ q : E → Bool, costOf a S q = 2 * bill S a P ∧
      ∀ v, exits a v ≠ ∅ → ¬(P v).Nonempty → ∃ e ∈ exits a v, q e := by
  choose Q hsub hnon hsum using fun v => one_charge (exits a v) (P v)
  let q (e : E) := decide (e ∈ Q (a e))
  have hprice (v : Fin n) :
      ∑ e ∈ exits a v, price q e = 2 * (units (exits a v) (P v) : ℝ) := by
    calc
      _ = ∑ e ∈ exits a v, (2 + if e ∈ Q v then 2 else 0 : ℝ) := by
        refine sum_congr rfl fun e he => ?_
        have hv : a e = v := (mem_filter.mp he).2
        by_cases hh : e ∈ Q v <;> norm_num [price,q,hv,hh]
      _ = _ := by
        rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hsub v),←hsum]
        simp
        ring
  refine ⟨q,?_,?_⟩
  · simp only [bill,Nat.cast_sum,mul_sum,← hprice]
    simp only [costOf,exits,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => by simp
  intro v hv ht
  obtain ⟨e,he⟩ := hnon v hv ht
  exact ⟨e,hsub _ he,by simp [q,(mem_filter.mp (hsub _ he)).2,he]⟩

theorem fixed (hg : ∀ e, M.Adj (a e) (b e))
    (ho : Accounts.Descends a b S rank)
    (hf : Flip a b A B S) (f : Fin n → ℕ)
    (hd : ∀ e, A e ∈ S → B e ∈ S → f (B e) < f (A e))
    (he : ∀ v ∈ S, v ∉ R → exits A v ≠ ∅)
    (hp : ∀ v ∈ S, Best a b v (exits A v) (P v)) :
    Rule M a b S R rank (2 * bill S A P) P := by
  have ho' : Accounts.Descends A B S rank := by
    intro e ha hb
    specialize hf e
    specialize ho e
    grind
  obtain ⟨q,hq,hget⟩ := reserved_cost S A P
  rw [←hq]
  apply Outer.Direct.Rule.flip (P:=P) (G:=M) (R:=R) (rank:=rank) hf
  apply Outer.Direct.reserved (P:=P) (hf.host hg) ho' q
  intro T hs ht hr
  obtain ⟨v,hv,hm⟩ := exists_min_image T f ht
  have hx (e) (hh : e ∈ exits A v) : A e ∈ T ∧ B e ∉ T := by
    have ha : A e = v := (mem_filter.mp hh).2
    have hin : A e ∈ T := ha.symm ▸ hv
    refine ⟨hin,fun hh => ?_⟩
    have hlt := hd e (hs hin) (hs hh)
    rw [ha] at hlt
    exact hlt.not_ge (hm _ hh)
  by_cases hn : (P v).Nonempty
  · obtain ⟨hc,hsub,_⟩ := (hp v (hs hv)).sound hn
    exact .inr ⟨v,hs hv,hc,fun e hh => hx _ (hsub hh)⟩
  obtain ⟨u,hu,hq'⟩ := hget v (he v (hs hv) (disjoint_left.mp hr hv)) hn
  exact .inl ⟨u,(hx _ hu).1,(hx _ hu).2,hq'⟩

theorem units_bound (hf : Flip a b A B S) (hr : Missing.Ready A B S R H)
    (hv : v ∈ S) (hp : Best a b v (exits A v) (P v)) :
    units (exits A v) (P v) ≤ 2 - (if v ∈ R then 2 else 0) + (if v ∈ H then 1 else 0) := by
  obtain ⟨hv',hb,ht⟩ := hr v hv
  by_cases hm : v ∈ R
  · simp [units,hm,hv'.mp hm]
  rw [ite_eq_right hm]
  by_cases hh : 1 + (if v ∈ H then 1 else 0) < (exits A v).card
  · obtain ⟨T,hc,hsub,hs⟩ := ht hh
    have hf' : Flip A B a b S := by intro e; specialize hf e; grind
    have hn := hp.finds ⟨T,hc,hsub,hf'.safe hs⟩
    simpa [units,hn] using hb
  unfold units
  split <;> omega

theorem bill_bound (hf : Flip a b A B S) (hr : Missing.Ready A B S R H)
    (hR : R ⊆ S) (hH : H ⊆ S) (hp : ∀ v ∈ S, Best a b v (exits A v) (P v)) :
    2 * (bill S A P : ℝ) ≤ 4 * (S.card : ℝ) + 2 * H.card - 4 * R.card := by
  have hh (v) (hv : v ∈ S) : (units (exits A v) (P v) : ℝ) ≤
      2 - (if v ∈ R then 2 else 0) + (if v ∈ H then 1 else 0) := by
    have hb := units_bound hf hr hv (hp _ hv)
    split_ifs at * <;> norm_num at * <;> exact_mod_cast hb
  have hu := sum_le_sum hh
  rw [sum_add_distrib,sum_sub_distrib,← sum_filter,← sum_filter,
      filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr hR,inter_eq_right.mpr hH] at hu
  simp only [sum_const,nsmul_eq_mul,bill,Nat.cast_sum] at *
  linarith

end
end Poly.Layout.Mandate
