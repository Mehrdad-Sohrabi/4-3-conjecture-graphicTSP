import Gap.Accounts

/-! # Installing ordered local rules in a common parity law -/
namespace Gap.Missing
open Finset Labelled
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {G : SimpleGraph V} {a b : E → V} {S R H : Finset V}
namespace Schedule
variable {P : V → Finset E} (A : Schedule G a b P S R H)
theorem expected_site [Fintype I] (p : I → ℝ) (B : I → E → Bool)
    (hs : ∑ i, p i = 1) (hm : ∀ e, a e ∈ S → (∑ i, if B i e then p i else 0) = 2/3) :
    ∑ i, p i * (3 * (length (A.matrix (B i)) + A.proxy (B i))) ≤
      4 * (S.card : ℝ) + 2 * H.card - 4 * R.card := by
  simp_rw [account,ideal,mul_sum]
  rw [sum_comm,sum_congr rfl (fun e he => Accounts.mean_direct p B hs A.reserve e (hm _ (mem_filter.mp he).2))]
  calc
    _ = ∑ v ∈ S, ∑ e ∈ exits a v, price A.reserve e := by
      simp only [exits,sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun e _ => by simp
    _ ≤ ∑ v ∈ S, (4 - (if v ∈ R then 4 else 0) + (if v ∈ H then 2 else (0 : ℝ))) :=
      sum_le_sum fun v hv => A.local_cost v hv
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← sum_filter,← sum_filter,
        filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr A.roots,
        inter_eq_right.mpr A.free]
      simp
      ring

end Schedule

theorem Schedule.net_site {P : V → Finset E} (A : Schedule G a b P S R H)
    [Fintype I] (p : I → ℝ) (B : I → E → Bool)
    (hs : ∑ i, p i = 1) (hm : ∀ e, a e ∈ S → (∑ i, if B i e then p i else 0) = 2/3) :
    ∑ i, p i * (3 * length (A.matrix (B i))) ≤
      4 * (S.card : ℝ) + 2 * H.card - 4 * R.card -
      ∑ e ∈ univ.filter (fun e => a e ∈ S ∧ A.paid e), price A.reserve e := by
  have he := A.expected_site p B hs hm
  simp only [mul_add,sum_add_distrib] at he
  have heq : ∑ i, p i * (3 * A.proxy (B i)) =
      ∑ e ∈ univ.filter (fun e => a e ∈ S ∧ A.paid e), price A.reserve e := by
    simp only [proxy,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun e he => Accounts.mean_direct p B hs _ _ (hm _ (mem_filter.mp he).2.1))
  rw [heq] at he
  exact le_sub_iff_add_le.mpr he

end Gap.Missing

namespace Gap.Accounts
open Finset Labelled Missing Assembly
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b A B : E → V} {rank : V → ℕ} {S R H : Finset V}
  {cost c : ℝ}

theorem Can.mono (h : Can G a b S R rank cost) (hc : cost ≤ c) :
    Can G a b S R rank c := by
  obtain ⟨P,hl,h⟩ := h
  refine ⟨P,hl,?_⟩
  intro I inst p C hw hh
  obtain ⟨M,hm,hM⟩ := h p C hw hh
  exact ⟨M,hm,hM.trans hc⟩

def Descends (a b : E → V) (S : Finset V) (rank : V → ℕ) :=
  ∀ e, a e ∈ S → b e ∉ S → rank (b e) < rank (a e)

theorem ordered (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b S rank)
    (hf : Flip a b A B S) (h : Ready A B S R H) (hR : R ⊆ S) (hH : H ⊆ S)
    (f : V → ℕ) (hd : ∀ e, A e ∈ S → B e ∈ S → f (B e) < f (A e)) :
    Can G a b S R rank (4 * (S.card : ℝ) + 2 * H.card - 4 * R.card) := by
  have hr : Flip A B a b S := by intro e; specialize hf e; grind
  have hi (v : V) : inc A B v = inc a b v := by
    ext e
    simp only [inc,mem_filter,mem_univ,true_and]
    specialize hf e
    grind
  have hs (e : E) : A e ∈ S ↔ a e ∈ S := by specialize hf e; grind
  have adj := hf.host hg
  obtain ⟨P,F,hP,hpaid⟩ := prepare h hR hH (fun _ => false)
    (G:=G) (fun e _ _ => adj e) f hd
  refine ⟨P,?_,?_⟩
  · intro v hv
    obtain ⟨hx,hy,hz⟩ := hP v hv
    exact ⟨hx,by rwa [← hi],hr.safe hz⟩
  intro I inst p C hw hh
  refine ⟨fun i => F.matrix (C i),?_,by simpa [hpaid] using F.net_site p C hw.prob (fun e he => hw.marginal _ ((hs e).mp he))⟩
  intro i
  refine ⟨matrix_symm _ _ _,?_,?_,?_⟩
  · intro v w hvw
    apply sum_eq_zero
    intro e _
    have h1 := adj e
    have h2 := h1.symm
    split_ifs <;> grind
  · intro v
    change Even (deg (Labelled.matrix A B (F.count (C i))) v + bill a b S (C i) v)
    rw [matrix_degree _ _ _ (fun e => (adj e).ne),hi,Nat.even_add]
    have eq : (∑ e ∈ inc a b v, F.count (C i) e) =
        ∑ e ∈ (inc a b v).filter (fun e => a e ∈ S), copies F.reserve (C i) e := by
      rw [sum_filter]
      exact sum_congr rfl fun e _ => by simp [Schedule.count,Schedule.actual,hpaid,hs]
    rw [eq,Terminal.copies_parity,filter_filter]
    rfl
  · intro T hT ht hdis
    obtain ⟨v,hv,hmin⟩ := exists_min_image T f ht
    have hv' := hT hv
    have hu : ∃ e, A e = v ∧ 0 < copies F.reserve (C i) e := by
      rcases F.cover v hv' (disjoint_left.mp hdis hv) with ⟨e,he,hres⟩|⟨hp,hsub⟩
      · exact ⟨e,(mem_filter.mp he).2,by cases hx : C i e <;> simp [copies,hx,hres]⟩
      obtain ⟨e,he,hbit⟩ := hh i v hv' hp
      exact ⟨e,(mem_filter.mp (hsub he)).2,by simp [copies,hbit]⟩
    obtain ⟨e,rfl,he⟩ := hu
    have hout : B e ∉ T := fun h' => (hd e hv' (hT h')).not_ge (hmin _ h')
    refine ⟨_,hv,_,hout,matrix_uses _ _ _ _ (by simp [Schedule.count,Schedule.actual,hpaid,hv',he]),?_⟩
    apply or_iff_not_imp_left.mpr
    intro hx
    specialize hf e
    specialize ho e
    grind

end
end Gap.Accounts
