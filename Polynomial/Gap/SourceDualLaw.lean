import Gap.SourceDualNetwork

/-!
# Realization for a connected interior

The physical graph retains both exit reservations. Every internal
vertex has a positive outgoing multiplicity in each outcome.
-/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Terminal Circle.Stem Slots
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G H : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d e : D}

def sole (A : E → V) (e : E) := decide ((exits A (A e)).card = 1)

structure BothOutcome (G : SimpleGraph V) (L : Exterior X V D) (p a : V)
    (C : D → Bool) (m : V → V → ℕ) : Prop where
  symm : ∀ i j, m i j = m j i
  supp : ∀ i j, ¬ G.Adj i j → m i j = 0
  connected : ∀ S : Finset V, S.Nonempty → p ∉ S → a ∉ S → 0 < cut m S
  parity : ∀ i, Even (deg m i + L.load C i)
  external : ∀ x, Even (chosen L.a L.b C x)
  saturation : ∀ x, x ≠ L.z → (inc L.a L.b x).card = 3 → chosen L.a L.b C x = 2

def BothLaw (G : SimpleGraph V) (L : Exterior X V D) (p a : V) (d e : D) : Prop :=
  Program L.a L.b L.z fun I _ w C =>
    ∃ M : I → V → V → ℕ,
    (∀ i, BothOutcome G L p a (C i) (M i)) ∧
    (∑ i, w i * (length (M i) + Circle.reserved (C i e) + Circle.reserved (C i d))) ≤
      4 * (Fintype.card V : ℝ) / 3


namespace Dual
variable (h : Dual G c p a A B f)
include h

theorem price_bound : (∑ e, price (sole A) e) ≤ 4 * (Fintype.card V : ℝ) - 8 := by
  calc
    _ = ∑ v, ∑ e ∈ exits A v, price (sole A) e := (sum_fiberwise univ A _).symm
    _ ≤ ∑ v : V, (4 - (if v = p then 4 else (0 : ℝ)) - if v = a then 4 else 0) := by
      apply sum_le_sum
      intro v _
      by_cases hv : Inner p a v
      · obtain ⟨e,he⟩ := h.down v hv
        have hpos := card_pos.mpr (show (exits A v).Nonempty from
          ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩⟩)
        have := h.bound v hv
        have hprice : ∀ d ∈ exits A v, price (sole A) d =
            if (exits A v).card = 1 then (4 : ℝ) else 2 := by
          intro d hd'
          simp [sole,price,(mem_filter.mp hd').2]
        rw [sum_congr rfl hprice]
        have ht : (exits A v).card = 1 ∨ (exits A v).card = 2 := by omega
        rcases ht with h'|h' <;> norm_num [hv.1,hv.2,h']
      have hn : exits A v = ∅ := eq_empty_of_forall_notMem fun e he =>
        hv ((mem_filter.mp he).2 ▸ h.tails e)
      have := h.region.distinct
      rw [hn,sum_empty]
      split_ifs <;> grind
    _ = _ := by simp [sum_sub_distrib]; ring

omit [Fintype X] in
theorem usable (C : D ⊕ E → Bool)
    (hg : Good (L.tail A) (L.head B) (pairs A) (marked A) C)
    (i : V) (hi : Inner p a i) :
    ∃ e, A e = i ∧ 0 < copies (sole A) (C ∘ inr) e := by
  obtain ⟨e,he⟩ := h.down _ hi
  by_cases hh : (exits A i).card = 1
  · exact ⟨e,he,by cases hj' : C (inr e) <;> simp [copies,sole,he,hh,hj']⟩
  have hpos := card_pos.mpr (show (exits A i).Nonempty from
    ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  have := h.bound i hi
  have hm : inr i ∈ pairs (X:=X) A :=
    mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩
  obtain ⟨j,_,hx,hy⟩ := (hg _).2.2 hm
  cases j with
  | inl j => simp [marked] at hx
  | inr j => exact ⟨j,by simpa [marked] using hx,by simp [copies,hy]⟩

theorem realize (C : D ⊕ E → Bool)
    (hg : Good (L.tail A) (L.head B) (pairs A) (marked A) C) :
    BothOutcome G L p a (C ∘ inl) (matrix A B (copies (sole A) (C ∘ inr))) := by
  refine ⟨matrix_symm _ _ _,?_,?_,?_,L.project A B C (fun i => (hg i).1),?_⟩
  · intro i j hn
    unfold matrix
    apply sum_eq_zero
    intro e _
    have := h.host e
    have := (h.host e).symm
    split_ifs <;> grind
  · intro S hS hp ht
    obtain ⟨i,hi,hmin⟩ := exists_min_image S f hS
    obtain ⟨e,rfl,he⟩ := h.usable C hg i
      ⟨ne_of_mem_of_not_mem hi hp,ne_of_mem_of_not_mem hi ht⟩
    have hb : B e ∉ S := fun hb => (h.desc e).not_ge (hmin _ hb)
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨_,hi,sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨_,mem_compl.mpr hb,matrix_uses _ _ _ e he⟩⟩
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


theorem network (hc : L.Effective c) (hl : L.Linked p a) (d e : D) : BothLaw G L p a d e := by
  have count : ∀ i ∈ pairs (X:=X) A,
      ((inc (L.tail A) (L.head B) i).filter fun e => marked A i e).card = 2 := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    rw [marked_set,card_image_of_injective _ Sum.inr_injective]
    exact (mem_filter.mp hv).2
  have hu : Uniform A B := by
    intro P hc i j
    apply h.region.constant P
    intro u v hh had
    obtain ⟨e,he⟩ := h.complete u v hh had
    specialize hc e
    grind
  apply Program.install L A B hu (pairs A) (marked A)
    (by simp [pairs]) (h.expanded_loopless L) (h.expanded_safe hl) (h.split_safe hl hc) count
  intro I inst w C _ h₂ h₃ h₄
  let U := fun i => C i ∘ (inr : E → D ⊕ E)
  let M := fun i => matrix A B (copies (sole A) (U i))
  have hmean : (∑ i, w i * (3 * length (M i))) = ∑ j, price (sole A) j := by
    simp only [M,matrix_length,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => mean_price w U h₂ (fun q => h₄ (inr q)) _ j
  refine ⟨M,
    fun i => h.realize _ (h₃ i),?_⟩
  have he := mean_reserved h₂ (h₄ (inl e))

  have hd := mean_reserved h₂ (h₄ (inl d))
  simp_rw [mul_left_comm (w _) 3,← mul_sum] at hmean he hd
  simp only [Function.comp_apply,mul_add,sum_add_distrib]
  linarith [h.price_bound]

end Dual

theorem Region.network (hg : Region G p a) (hc : Inner p a c) (he : L.Effective c)
    (h₂ : (neigh G c).card = 2) (hl : L.Linked p a)
    (_ha : Exit L a d) (_hp : Exit L p e) : BothLaw G L p a d e := by
  obtain ⟨E,inst,A,B,f,h⟩ := hg.orient hc h₂
  exact h.network he hl _ _

omit [Fintype X] in
theorem BothLaw.mono (h : BothLaw H L p a d e) (hsub : H ≤ G) : BothLaw G L p a d e := by
  apply Program.map h
  rintro I inst w B _ _ _ ⟨M,h₄,ht⟩
  refine ⟨M,?_,ht⟩
  intro i
  have hi := h₄ i
  exact ⟨hi.symm,fun u v he => hi.supp u v (mt (fun h => hsub h) he),hi.connected,
    hi.parity,hi.external,hi.saturation⟩

end Gap.Source
