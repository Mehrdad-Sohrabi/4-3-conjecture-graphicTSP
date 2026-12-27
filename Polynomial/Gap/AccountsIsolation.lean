import Gap.AccountsGates
import Gap.AccountsCycle

/-! # Odd boundary parity gives a genuine exterior bypass -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {B : E → Bool}

omit [Fintype V] [DecidableEq E] in
lemma cut_parity (hl : ∀ e, a e ≠ b e)
    (hb : ∀ v, Even ((inc a b v).filter fun e => B e).card) (T : Finset V) :
    Even (∑ e, ((if a e ∈ T then (B e).toNat else 0) + (if b e ∈ T then (B e).toNat else 0))) := by
  have hh := even_sum (s:=T) _ (fun v _ => hb v)
  simp only [inc,card_filter,filter_filter] at hh
  rw [sum_comm] at hh
  convert hh using 1
  apply sum_congr rfl
  intro e _
  have ha (v : V) :
      (if a e = v then (B e).toNat else 0) + (if b e = v then (B e).toNat else 0) =
        if (a e = v ∨ b e = v) ∧ B e then 1 else 0 := by
    have := hl e
    cases B e <;> simp; split_ifs <;> grind
  simp_rw [← ha]
  simp [sum_add_distrib]

theorem no_split_even (hl : ∀ e, a e ≠ b e)
    (hb : ∀ v, Even ((inc a b v).filter fun e => B e).card)
    {v : V} {T : Finset E} (ht : T ⊆ inc a b v)
    (hn : ¬ Safe a b v (fun e => decide (e ∈ T))) :
    Even (T.filter fun e => B e).card := by
  let W := univ.filter fun x => x ≠ v ∧ ∃ e ∈ T, ∃ y, Touch a b v e y ∧ Outside a b v y x
  have hv : v ∉ W := by simp [W]
  have meet (e : E) (x : V) (h : Touch a b v e x) : x ∈ W ↔ e ∈ T := by
    constructor
    · intro hx
      obtain ⟨_,_,d,hd,y,ht',ho⟩ := mem_filter.mp hx
      exact by_contra fun he => hn ⟨d,e,y,x,decide_eq_true hd,decide_eq_false he,ht',h,ho⟩
    intro he
    have hne : x ≠ v := by have := hl e; unfold Touch at h; grind
    exact mem_filter.mpr ⟨mem_univ _,hne,e,he,x,h,fun _ _ => Iff.rfl⟩
  have eq (e : E) (ha : a e ≠ v) (hb' : b e ≠ v) : a e ∈ W ↔ b e ∈ W := by
    constructor
    · intro hx
      obtain ⟨_,_,d,hd,y,ht',ho⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _,hb',d,hd,y,ht',fun U hU => (ho U hU).trans (hU e ha hb')⟩
    intro hx
    obtain ⟨_,_,d,hd,y,ht',ho⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,ha,d,hd,y,ht',fun U hU => (ho U hU).trans (hU e ha hb').symm⟩
  have hx := cut_parity hl hb W
  have he := hx
  have hsum : Even ((∑ e, ((if a e ∈ W then (B e).toNat else 0) +
      (if b e ∈ W then (B e).toNat else 0))) + (T.filter fun e => B e).card) := by
    have hT : (T.filter fun e => B e) = univ.filter (fun e => e ∈ T ∧ B e) := by ext; simp
    rw [hT,card_filter,← sum_add_distrib]
    apply even_sum
    intro e _
    by_cases ha : a e = v
    · have hh := meet e (b e) (.inl ⟨ha,rfl⟩)
      by_cases hm : e ∈ T <;> cases h : B e <;> simp [ha,hv,hh,hm]
    by_cases hz : b e = v
    · have hh := meet e (a e) (.inr ⟨hz,rfl⟩)
      by_cases hm : e ∈ T <;> cases h : B e <;> simp [hz,hv,hh,hm]
    have hn' : e ∉ T := fun hm => ((mem_filter.mp (ht hm)).2).elim ha hz
    by_cases h : b e ∈ W <;> simp [hn',eq e ha hz,h,← two_mul]
  exact (Nat.even_add.mp hsum).mp he

def marks (a b : E → V) (S : Finset V) (B : E → Bool) (v : V) :=
  ((Missing.inner a b S v).filter fun e => B e).card

omit [DecidableEq E] in
lemma even_total (hl : ∀ e, a e ≠ b e) : Even (∑ v, marks a b S B v) := by
  simp only [marks,Missing.inner,inc,filter_filter,card_filter]
  rw [sum_comm]
  apply even_sum
  intro e _
  by_cases hh : (a e ∈ S ∧ b e ∈ S) ∧ B e
  · obtain ⟨⟨ha,hb⟩,he⟩ := hh
    simp only [ha,hb,he,and_self,and_true]
    rw [← card_filter,show univ.filter (fun v => a e = v ∨ b e = v) = {a e,b e} from ?_,card_pair (hl e)]
    · decide
    ext v
    simp [eq_comm]
  apply (show ∀ n : ℕ, n = 0 → Even n from by rintro _ rfl; exact Even.zero)
  apply sum_eq_zero
  intro v _
  exact ite_eq_right (by tauto)

theorem parity_two (hl : ∀ e, a e ≠ b e)
    (hb : ∀ v, Even ((inc a b v).filter fun e => B e).card) (hst : s ≠ t)
    (hn : ∀ v ∈ S, v ≠ s → v ≠ t →
      ¬ Safe a b v (fun e => decide (e ∈ Missing.inner a b S v))) :
    ∀ v, Odd (marks a b S B v) ↔
      flag (Missing.inner a b S s) B = true ∧ (v = s ∨ v = t) := by
  have he (v : V) (hs : v ≠ s) (ht : v ≠ t) : Even (marks a b S B v) := by
    by_cases hv : v ∈ S
    · exact no_split_even hl hb (filter_subset _ _) (hn v hv hs ht)
    have hz : Missing.inner a b S v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      simp only [Missing.inner,inc,mem_filter] at he
      grind
    simp [marks,hz]
  have hx := even_total (S:=S) (B:=B) hl
  rw [← add_sum_erase _ _ (mem_univ s),← add_sum_erase _ _ (mem_erase.mpr
    ⟨hst.symm,mem_univ t⟩)] at hx
  have h₀ : Even (∑ v ∈ (univ.erase s).erase t, marks a b S B v) :=
    even_sum _ (fun v hv => he v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1)
  rw [Nat.even_add,Nat.even_add,iff_true_intro h₀,iff_true] at hx
  intro v
  rw [flag,decide_eq_true_eq]
  change Odd (marks a b S B v) ↔ Odd (marks a b S B s) ∧ _
  simp only [← Nat.not_even_iff_odd]
  by_cases h : v = s
  · simp [h]
  by_cases h' : v = t
  · simp [h',hx]
  simp [h,h',he v h h']

end
end Gap.Accounts
