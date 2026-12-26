import Gap.SourceNetwork
import Gap.Replacement

/-!
# Realization of the ordered piece

The projected law selects at least one member of every outgoing pair.
Only a sole outgoing edge needs a reservation. Every physical vertex
can therefore reach the sink, and the internal degree has the parity
prescribed by the transported exterior incidences.
-/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Terminal
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D}

namespace Exterior
def load (L : Exterior X V D) (C : D → Bool) (i : V) :=
  ((inc L.a L.b L.z).filter fun d => L.site d = i ∧ C d).card

omit [Fintype V] [Fintype X] in
theorem inside (L : Exterior X V D) (A B : E → V) (C : D ⊕ E → Bool) (i : V) :
    chosen (L.tail A) (L.head B) C (inr i) =
      L.load (C ∘ inl) i + chosen A B (C ∘ inr) i := by
  simp only [chosen,load,inc,card_filter,sum_filter,Fintype.sum_sum_type,Function.comp_apply]
  congr 1
  · apply sum_congr rfl
    intro d _
    simp only [tail,head,attach,Sum.elim_inl]
    split_ifs <;> grind
  · apply sum_congr rfl
    intro e _
    simp only [tail,head,Sum.elim_inr,Sum.inr.injEq]

omit [Fintype V] [Fintype X] in
theorem outside (L : Exterior X V D) (A B : E → V) (C : D ⊕ E → Bool) (x : X)
    (hx : x ≠ L.z) :
    chosen (L.tail A) (L.head B) C (inl x) = chosen L.a L.b (C ∘ inl) x := by
  simp only [chosen,inc,card_filter,sum_filter,Fintype.sum_sum_type,Function.comp_apply]
  have he (e : E) : (if L.tail A (inr e) = Sum.inl x ∨ L.head B (inr e) = Sum.inl x
      then if C (inr e) then 1 else (0:ℕ) else 0) = 0 := by simp [tail,head]
  simp only [he,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro d _
  simp only [tail,head,attach,Sum.elim_inl]
  split_ifs <;> grind

omit [Fintype V] in
theorem project (L : Exterior X V D) (A B : E → V) (C : D ⊕ E → Bool)
    (he : ∀ i, Even (chosen (L.tail A) (L.head B) C i)) :
    ∀ x, Even (chosen L.a L.b (C ∘ inl) x) := by
  have hother (x : X) (hx : x ≠ L.z) : Even (chosen L.a L.b (C ∘ inl) x) :=
    by rw [← L.outside A B C x hx]; exact he _
  have hsum : Even (∑ x, chosen L.a L.b (C ∘ inl) x) := by
    simp only [chosen,inc,card_filter,sum_filter,Function.comp_apply]
    rw [sum_comm]
    apply even_sum
    intro e _
    refine ⟨if C (inl e) then 1 else 0,?_⟩
    rw [← sum_filter]
    have hf : univ.filter (fun x => L.a e = x ∨ L.b e = x) = {L.a e,L.b e} := by
      ext i
      simp [eq_comm]
    rw [hf,sum_insert (by simpa using L.loopless e),sum_singleton]
  rw [← sum_erase_add _ _ (mem_univ L.z)] at hsum
  intro x
  by_cases hx : x = L.z
  · subst x
    exact (Nat.even_add.mp hsum).mp (even_sum _ (fun j hj => hother j (mem_erase.mp hj).1))
  exact hother x hx

end Exterior

structure Outcome (G : SimpleGraph V) (L : Exterior X V D) (C : D → Bool)
    (m : V → V → ℕ) : Prop where
  physical : Replacement.Physical G m
  parity : ∀ i, Even (deg m i + L.load C i)
  external : ∀ x, Even (chosen L.a L.b C x)
  saturation : ∀ x, x ≠ L.z → (inc L.a L.b x).card = 3 → chosen L.a L.b C x = 2

namespace Plan
variable (h : Plan G c p A B f)
include h

omit [Fintype X] in
theorem survives_pair (R : E → Bool)
    (hcov : ∀ i, i ≠ p → Covered (aug A p) (aug B c) (aug R false) i)
    (C : D ⊕ E → Bool) (hg : Good (L.tail A) (L.head B) (pairs A) (marked A) C)
    (i : V) (hi : i ≠ p) : ∃ e, A e = i ∧ 0 < copies R (C ∘ inr) e := by
  rcases hcov i hi with ⟨d,hd,hR⟩|⟨_,he⟩
  · cases d with
    | none => contradiction
    | some d =>
      change R d = true at hR
      exact ⟨d,(mem_filter.mp hd).2,by unfold copies; rw [ite_eq_left hR];split <;> decide⟩
  rw [card_exits _ _ _ hi] at he
  have hp : inr i ∈ pairs (X:=X) A :=
    mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,le_antisymm (h.at_most_two i hi) he⟩,rfl⟩
  obtain ⟨e,he,hm,hs⟩ := (hg (inr i)).2.2 hp
  cases e with
  | inl e => contradiction
  | inr e =>
    exact ⟨e,of_decide_eq_true hm,by simp [copies,hs]⟩

omit [Fintype X] [Fintype D] in
theorem linked (M : E → ℕ) (he : ∀ i, i ≠ p → ∃ e, A e = i ∧ 0 < M e) :
    Replacement.Physical G (matrix A B M) := by
  have hd (i : V) : Even (∑ e ∈ inc A B i, (M e + M e)) :=
    even_sum _ (fun e _ => ⟨M e,rfl⟩)
  have ht := matrix_tour A B (fun e => M e + M e) h.host hd p f h.desc (by
    intro i hi
    obtain ⟨e,rfl,hpos⟩ := he i hi
    exact ⟨e,rfl,by omega⟩)
  have heq : matrix A B (fun e => M e + M e) = matrix A B M + matrix A B M := by
    funext i j
    simp only [matrix,Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> omega
  rw [heq] at ht
  refine ⟨matrix_symm _ _ _,?_,?_⟩
  · intro i j hij
    have := ht.supp i j hij
    simp only [Pi.add_apply] at this
    omega
  intro S hs hn
  have := ht.conn S hs hn
  simp only [cut,Pi.add_apply,sum_add_distrib] at this
  unfold cut
  omega

theorem realize (R : E → Bool)
    (hcov : ∀ i, i ≠ p → Covered (aug A p) (aug B c) (aug R false) i)
    (C : D ⊕ E → Bool) (hg : Good (L.tail A) (L.head B) (pairs A) (marked A) C) :
    Outcome G L (C ∘ inl) (matrix A B (copies R (C ∘ inr))) := by
  refine ⟨h.linked _ (h.survives_pair R hcov C hg),?_,
    L.project A B C (fun i => (hg i).1),?_⟩
  · intro i
    have he := (hg (inr i)).1
    rw [L.inside,Nat.even_add] at he
    rw [matrix_degree _ _ _ h.loopless,Nat.even_add,copies_parity]
    exact he.symm
  intro x hx hdeg
  have hdeg' : (inc (L.tail A) (L.head B) (inl x)).card = 3 := by
    simpa [chosen,hdeg] using L.outside A B (fun _ => true) x hx
  rw [← L.outside A B C x hx]
  exact (hg _).2.1 (by simp [pairs]) hdeg'

end Plan

/-- One fixed expansion can be used within an arbitrary common law.
The exterior labels are an embedded subset of the enlarged label set. -/
def Model (G : SimpleGraph V) (L : Exterior X V D) : Prop :=
  ∃ (Y F : Type) (_ : Fintype Y) (_ : DecidableEq Y) (_ : Fintype F)
    (l r : F → Y) (j : D ↪ F) (M : (F → Bool) → V → V → ℕ),
    (∀ d, l d ≠ r d) ∧ noBridge l r ∧
    (∀ B, Valid l r B → Outcome G L (B ∘ j) (M B)) ∧
    ∀ {I : Type} [Fintype I] (w : I → ℝ) (B : I → F → Bool), (∑ i, w i) = 1 →
      (∀ d, (∑ i, if B i d then w i else 0) = 2/3) →
      ∑ i, w i * (3 * length (M (B i))) ≤ 4 * ((Fintype.card V : ℝ) - 1)

theorem Plan.model (h : Plan G c p A B f) (hc : L.Effective c) : Model G L := by
  have hp (x) (hx : x ∈ pairs (X:=X) A) :
      ((inc (L.tail A) (L.head B) x).filter fun e => marked A x e).card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [marked_set,card_image_of_injective _ Sum.inr_injective]
    exact (mem_filter.mp hi).2
  obtain ⟨Y,F,instY,decY,instF,l,r,j,h₁,h₂,h₃⟩ := expand_pairs (pairs A) (marked A)
    (h.expanded_loopless L) (h.expanded_safe L) (h.split_safe hc) hp
  obtain ⟨R,hR,hcov⟩ := reserves A B c p h.loopless f h.desc h.source
    (fun i _ => h.degrees i) h.down h.up
  let U := fun C : F → Bool => C ∘ j ∘ (inr : E → D ⊕ E)
  let k : D ↪ D ⊕ E := ⟨inl,Sum.inl_injective⟩
  refine ⟨Y,F,instY,decY,instF,l,r,k.trans j,fun C => matrix A B (copies R (U C)),
    h₁,h₂,fun C hC => h.realize R hcov _ (h₃ C hC),?_⟩
  intro I inst w C hs hm
  simp only [matrix_length,mul_sum]
  rw [sum_comm]
  exact le_trans (le_of_eq (sum_congr rfl fun e _ =>
    mean_price w (fun i => U (C i)) hs (fun q => hm (j (inr q))) R e)) hR

omit [Fintype X] in
theorem Model.network (h : Model G L) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (C : I → D → Bool) (m : I → V → V → ℕ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ e, (∑ i, if C i e then w i else 0) = 2/3) ∧ (∀ i, Outcome G L (C i) (m i)) ∧
      ∑ i, w i * (3 * length (m i)) ≤ 4 * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨Y,F,instY,decY,instF,l,r,j,M,hl,hb,hM,hm⟩ := h
  obtain ⟨I,inst,w,C,h₁,h₂,h₃,h₄⟩ := parity l r hl hb
  exact ⟨I,inst,w,fun i => C i ∘ j,fun i => M (C i),h₁,h₂,
    fun e => h₄ (j e),fun i => hM _ (h₃ i),hm w C h₂ h₄⟩

theorem one_site {corners : Finset V} (h : Input G p corners L.Effective) : Model G L := by
  obtain ⟨c,E,inst,A,B,f,hc,h⟩ := h.order
  exact h.model hc

end Gap.Source
