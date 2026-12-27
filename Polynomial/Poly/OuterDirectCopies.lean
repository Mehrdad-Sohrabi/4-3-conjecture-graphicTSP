import Poly.OuterDirectCore

/-! # Free edges, reservations, and double-copy repairs -/

namespace Poly.Outer.Direct
open Finset Gap Gap.Assembly Gap.Accounts Gap.Missing Gap.Labelled
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : SimpleGraph V} {a b A B : E → V} {S R : Finset V} {rank : V → ℕ}
  {P Q : V → Finset E} {c : ℝ} {C : E → Bool}

omit [Fintype V] in
theorem matrix_reflects (hl : ∀ e, a e ≠ b e) {w : E → ℕ}
    (hw : ∀ e, Even (w e + if a e ∈ S ∧ C e then 1 else 0)) :
    Reflects a b S C (Labelled.matrix a b w) := by
  intro i j
  rw [matrix,charged,card_filter,← sum_add_distrib]
  refine even_sum _ (fun e _ => ?_)
  have hn := hl e
  have he := hw e
  by_cases h : a e = i ∧ b e = j
  · obtain ⟨rfl,rfl⟩ := h
    simpa [hn,hn.symm] using he
  by_cases h' : a e = j ∧ b e = i
  · obtain ⟨rfl,rfl⟩ := h'
    simpa [hn,hn.symm] using he
  simp only [h,h',or_self,and_false,ite_false,add_zero]
  split_ifs <;> grind

omit [Fintype V] in
theorem Reflects.flip {m : Piece V} (hf : Flip a b A B S) (h : Reflects A B S C m) :
    Reflects a b S C m := by
  intro i j
  have he : charged a b S C i j = charged A B S C i j := by
    unfold charged
    apply congrArg Finset.card
    ext e
    specialize hf e
    simp only [mem_filter,mem_univ,true_and]
    grind
  rw [he]
  exact h _ _

theorem Rule.localize (h : Rule G a b S R rank c P) (he : ∀ i ∈ S, Q i = P i) :
    Rule G a b S R rank c Q := by
  intro I inst p B hw hh
  refine h p B hw ⟨?_,?_⟩
  · intro i v hv
    rw [← he v hv]
    exact hh.1 i v hv
  intro v hv
  rw [← he v hv]
  exact hh.2 v hv

def loads (a : E → V) (S : Finset V) (r C : E → Bool) (e : E) :=
  if a e ∈ S then copies r C e else 0

def costOf (a : E → V) (S : Finset V) (r : E → Bool) :=
  ∑ e ∈ univ.filter (fun e => a e ∈ S), price r e

omit [Fintype V] in
theorem loads_reflect (hl : ∀ e, a e ≠ b e) (r C : E → Bool) :
    Reflects a b S C (matrix a b (loads a S r C)) := by
  refine matrix_reflects hl ?_
  intro e
  by_cases ha : a e ∈ S <;> cases he : C e <;> cases hr : r e <;>
    simp [loads,copies,ha,he,hr]

theorem loads_local (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    {r : E → Bool} (h : ∀ T ⊆ S, T.Nonempty → Disjoint T R →
      ∃ e, a e ∈ T ∧ b e ∉ T ∧ (C e = true ∨ r e = true)) :
    Local G a b S R rank C (matrix a b (loads a S r C)) := by
  refine ⟨matrix_symm _ _ _,?_,?_,?_⟩
  · intro i j hij
    refine sum_eq_zero fun e _ => ?_
    have h₁ := hg e
    have h₂ := h₁.symm
    split_ifs <;> grind
  · intro i
    rw [matrix_degree _ _ _ (fun e => (hg e).ne),Nat.even_add]
    have he : ∑ e ∈ inc a b i, loads a S r C e =
        ∑ e ∈ (inc a b i).filter (fun e => a e ∈ S), copies r C e := by
      rw [sum_filter]
      rfl
    rw [he,Terminal.copies_parity,filter_filter]
    rfl
  intro T hs ht hd
  obtain ⟨e,hi,hj,he⟩ := h T hs ht hd
  refine ⟨_,hi,_,hj,matrix_uses _ _ _ e ?_,or_iff_not_imp_left.mpr (ho e (hs hi))⟩
  simp only [loads,hs hi,ite_true,copies]
  split_ifs <;> grind

theorem loads_price {I : Type} [Fintype I] {p : I → ℝ} {B : I → E → Bool}
    (hw : SiteLaw a b S p B) (r : E → Bool) :
    (∑ i, p i * (3 * length (matrix a b (loads a S r (B i))))) = costOf a S r := by
  have he (i : I) : length (matrix a b (loads a S r (B i))) =
      ∑ e ∈ univ.filter (fun e => a e ∈ S), (copies r (B i) e : ℝ) := by
    rw [matrix_length,sum_filter]
    simp [loads]
  simp only [he,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e he => mean_direct p B hw.prob r e (hw.marginal e (mem_filter.mp he).2)

theorem reserved (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    (r : E → Bool) (h : ∀ T ⊆ S, T.Nonempty → Disjoint T R →
      (∃ e, a e ∈ T ∧ b e ∉ T ∧ r e = true) ∨
      ∃ v ∈ S, (P v).card = 2 ∧ ∀ e ∈ P v, a e ∈ T ∧ b e ∉ T) :
    Rule G a b S R rank (costOf a S r) P := by
  intro I inst p B hw hh
  refine ⟨_,?_,fun i => loads_reflect (S:=S) (fun e => (hg e).ne) r (B i),
    (loads_price hw r).le⟩
  intro i
  refine loads_local hg ho ?_
  intro T hs ht hd
  rcases h T hs ht hd with ⟨e,hi,hj,hr⟩|⟨v,hv,he,hm⟩
  · exact ⟨e,hi,hj,.inr hr⟩
  obtain ⟨e,he,hb⟩ := hh.1 i v hv he
  exact ⟨e,(hm e he).1,(hm e he).2,.inl hb⟩

end Poly.Outer.Direct
