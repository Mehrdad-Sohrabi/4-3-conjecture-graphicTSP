import Gap.SourceMobileWiring

/-! Charging a connected internal realization and a family of exits,
with the same outside law at every member. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Accounts Missing
open scoped Classical
variable {V X D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] [Fintype E] [DecidableEq E] {G : SimpleGraph V} {a b : E → V}
    {rank : V → ℕ} {S R : Finset V}

def Body (G : SimpleGraph V) (L : Exterior X V D) (c : ℝ) : Demand D :=
  fun I _ w C => ∃ m : I → V → V → ℕ, (∀ i, Replacement.Physical G (m i)) ∧
    (∀ i v, Even (deg (m i) v + L.load (C i) v)) ∧ (∑ i, w i * (3 * length (m i))) ≤ c

omit [Fintype D] [Fintype X] [DecidableEq X] in
theorem Mobile.free {a b : D → X} {x : X} {Q : Demand D}
    (h : ∀ (I : Type) [Fintype I] (w : I → ℝ) (C : I → D → Bool), Q I w C) :
    Mobile a b x Q := by
  intro Y F fy dy ff A B y j hl hb _
  exact ⟨Y,F,fy,dy,ff,A,B,Function.Embedding.refl F,Function.Embedding.refl Y,
    hl,hb,fun v _ => Station.refl _ _ _,fun C hC v => (hC v).1,fun I _ w _ _ _ _ _ => h I w _⟩

lemma append_connected (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    {B r : E → Bool} {m : ↥S → ↥S → ℕ}
    (hr : Disjoint S R → ∃ e ∈ outgoing a b S, r e = true ∨ B e = true)
    (hsym : ∀ i j, m i j = m j i)
    (hsupp : ∀ i j : ↥S, ¬ G.Adj i.val j.val → m i j = 0)
    (hev : ∀ i : ↥S, Even (deg m i + marks a b S B i.val))
    (hconn : ∀ T, T.Nonempty → T ≠ univ → 0 < cut m T) :
    Local G a b S R rank B (append a b S r B m) := by
  refine ⟨?_,?_,append_parity (fun e => (hg e).ne) hev,?_⟩
  · intro i j
    unfold append
    rw [matrix_symm]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [Blocks.extend,hi,hj]
    exact hsym _ _
  · intro i j hij
    unfold append
    have he : Blocks.extend m i j = 0 := by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [Blocks.extend,hi,hj]
      exact hsupp ⟨i,hi⟩ ⟨j,hj⟩ hij
    rw [he,zero_add]
    apply sum_eq_zero
    intro e _
    have h₁ := hg e
    have h₂ := h₁.symm
    split_ifs <;> grind
  intro T hT ht hd
  by_cases he : T = S
  · subst T
    obtain ⟨e,he,her⟩ := hr hd
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    refine ⟨_,ha,_,hb,?_,.inr (ho e ha hb)⟩
    apply lt_of_lt_of_le _ (Nat.le_add_left _ _)
    apply matrix_uses
    rw [outCount,ite_eq_left he]
    rcases her with he|he <;> simp [copies,he]; split <;> decide
  obtain ⟨u,hu⟩ := ht
  have ht' : (Blocks.shore S T).Nonempty :=
    ⟨⟨u,hT hu⟩,Blocks.mem_shore.mpr hu⟩
  have hn : Blocks.shore S T ≠ univ := by
    intro hh
    apply he
    exact Subset.antisymm hT (fun x hx => Blocks.mem_shore.mp
      (show (⟨x,hx⟩ : ↥S) ∈ Blocks.shore S T by simp only [hh,mem_univ]))
  have hp := hconn _ ht' hn
  by_contra! hz
  apply hp.ne'
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have hm := hz i.val (Blocks.mem_shore.mp hi) j.val (mt Blocks.mem_shore.mpr (mem_compl.mp hj))
  by_contra hh
  have he : 0 < Blocks.extend m i.val j.val := by
    simpa [Blocks.extend] using Nat.pos_of_ne_zero hh
  exact (hm (Nat.add_pos_left he _)).1 j.property

end Gap.Source

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G M : SimpleGraph V}
    (X : Wiring M G) {k : Member M} {R : Finset V} {c b : ℝ} {w : I → ℝ}
    {C : I → ↥X.labels → Bool}

lemma fare_body (ho : X.Down k) (hl : Law X.firstEnd X.lastEnd w C)
    (hb : Body (inside k) (X.face k) c I w C) (r : X.Wire → Bool)
    (hr : ∀ i, Disjoint (fiber k) R → ∃ d : ↥X.labels,
      Sum.inr d ∈ X.outs k ∧ (r (.inr d) = true ∨ C i d = true))
    (hp : c + ∑ e ∈ X.outs k, price r e ≤ b) :
    X.Fare k R b I w C := by
  obtain ⟨m,hm,he,hc⟩ := hb
  let B (i) := X.faceBits k (C i) (m i)
  let N (i) := append X.a X.b (fiber k) r (B i) (m i)
  have hv (i) := X.face_valid (hm i).symm (hm i).supp (he i)
  refine ⟨B,N,fun i => X.faceBits_old _ _,fun i => (hv i).1,?_,?_⟩
  · intro i
    refine append_connected X.physical ho ?_ (hm i).symm
      (fun u v hh => (hm i).supp _ _ (mt (fun hu => X.host hu) hh)) ?_ (hm i).conn
    · intro hd
      obtain ⟨d,ho,hd⟩ := hr i hd
      exact ⟨_,ho,hd.imp_right (fun h => (X.faceBits_old _ _ _).trans h)⟩
    intro v
    rw [Nat.even_add,← Nat.not_odd_iff_even (n:=marks X.a X.b (fiber k) (B i) v.val)]
    rw [show Odd (marks X.a X.b (fiber k) (B i) v.val) ↔ _ from (hv i).2 v,Nat.not_odd_iff_even]
    exact Nat.even_add.mp (he i v)
  simp only [N,append_length,mul_add,mul_sum,sum_add_distrib]
  refine le_trans (add_le_add hc ?_) hp
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro e he
  obtain ⟨d,rfl,_⟩ := X.face_exit he
  have hp' := mean_price w C hl.prob hl.marginal (fun d => r (.inr d)) d
  simpa only [B,copies,X.faceBits_old,price] using hp'

end Gap.Ear.Wiring
