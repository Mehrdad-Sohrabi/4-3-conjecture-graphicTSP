import Gap.PivotPrice

/-! # Adding remote pair requests to the common law -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k : C.Piece}
  {R : Finset V} {c : ℝ}

variable (X)

theorem assemble_rates (v : V) (root : C.Piece → Finset V) (cost : C.Piece → ℝ)
    (hr : ∀ k, root k ⊆ {v}) (h : ∀ k, X.Rate k (root k) (cost k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ ∑ k, cost k := by
  choose L P hP hM using fun k => (h k).prepare
  obtain ⟨I,inst,p,B,law,hh,hm⟩ := Batch.law L P C.subcubic hP
  have hp := law.pos
  have hs := law.prob
  have he := law.even
  choose M hloc hcost using fun k => hM k p B (law.restrict _) (hh k) (hm k)
  let N (i : I) (k : C.Piece) := M k i
  have hn : (univ : Finset I).Nonempty := by
    by_contra! hn
    simp [hn] at hs
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => 3 * length (total (N i))) hn
  refine ⟨_,Accounts.combine (owner:=part C.packing) (cell:=fiber) (root:=root) (base:=v)
    (rank:=X.level) (fun _ _ => mem_fiber) hr (fun A i hi j hj => X.level_eq A hi hj) (he i) (N i) (fun k => hloc k i),?_⟩
  calc
    _ = (∑ j, p j) * (3 * length (total (N i))) := by rw [hs,one_mul]
    _ ≤ ∑ j, p j * (3 * length (total (N j))) := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi _ hj) (hp j)
    _ = ∑ k, ∑ j, p j * (3 * length (N j k)) := by
      simp only [sum_length,mul_sum]
      exact sum_comm
    _ ≤ _ := sum_le_sum fun k _ => hcost k

theorem finish_rates {T : Finset C.Piece} (h : X.Paid T) (v : V)
    (roots : C.Piece → Finset V) (price : C.Piece → ℝ)
    (hr : ∀ k ∉ T, roots k ⊆ {v})
    (hp : ∀ k ∉ T, X.Rate k (roots k) (price k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ (∑ k ∈ T, base k) + ∑ k ∈ Tᶜ, price k := by
  let cost (k) := if k ∈ T then X.fee k else price k
  let root (k) := if k ∈ T then ∅ else roots k
  have hr' (k) : root k ⊆ {v} := by
    by_cases hk : k ∈ T
    · simp [root,hk]
    simpa [root,hk] using hr k hk
  have hp' (k) : X.Rate k (root k) (cost k) := by
    by_cases hk : k ∈ T
    · apply Or.inl
      simpa [pay,root,cost,hk] using h.1 k hk
    simpa [root,cost,hk] using hp k hk
  obtain ⟨t,ht,hh⟩ := X.assemble_rates v root cost hr' hp'
  refine ⟨t,ht,hh.trans ?_⟩
  rw [← sum_add_sum_compl T cost]
  apply add_le_add
  · exact le_trans (sum_le_sum fun k hk => (show cost k = X.fee k from ite_eq_left hk).le) h.2
  exact sum_le_sum fun k hk => (show cost k = price k from ite_eq_right (mem_compl.mp hk)).le

theorem combine_rates (r : C.Piece) {T : Finset C.Piece} (h : X.Paid T) (hr : r ∉ T)
    (v : V) (m : C.Piece → ℕ)
    (hp : ∀ k ∉ T, X.Rate k (if k = r then {v} else ∅)
      (base k + 2 * m k - if k = r then 4 else 0)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ k, m k : ℕ) := by
  let price (k) := base k + 2 * m k - if k = r then (4 : ℝ) else 0
  obtain ⟨t,ht,hh⟩ := X.finish_rates h v (fun k => if k = r then {v} else ∅) price
    (fun _ _ => by split <;> simp) hp
  have hle : (∑ k ∈ T, base k) ≤ ∑ k ∈ T, price k := by
    refine sum_le_sum ?_
    intro k hk
    have he := ne_of_mem_of_not_mem hk hr
    simp [price,he]
  have hsum := add_le_add_left hle (∑ k ∈ Tᶜ, price k)
  have hb : ∑ k : C.Piece, base k = 4 * (Fintype.card V : ℝ) := by
    simp only [base,← mul_sum,← Nat.cast_sum,fiber,card_filter]
    rw [sum_comm]
    simp
  have heq : ∑ k, price k = 4 * (Fintype.card V : ℝ) + 2 * (∑ k, m k : ℕ) - 4 := by
    simp only [price,sum_sub_distrib,sum_add_distrib,hb,← mul_sum,← Nat.cast_sum,
      sum_ite_eq',mem_univ,ite_true]
  exact ⟨t,ht,by linarith [sum_add_sum_compl T price]⟩

end Gap.Ear.Wiring
