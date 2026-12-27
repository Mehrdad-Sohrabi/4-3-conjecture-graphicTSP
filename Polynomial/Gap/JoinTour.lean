import Gap.JoinMix
import Gap.SourceMixedRing

/-! # Combining arbitrary member replacements, safe pairs and redirected cycles -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k : C.Piece}
  {R : Finset V} {c : ℝ}


def MixRate (X : Wiring C.packing G) (k : C.Piece) (R : Finset V) (c : ℝ) :=
  X.Rate k R c ∨ X.ReadyFare k R c

lemma Accountable.mix (h : X.Accountable k R c) : X.MixRate k R c :=
  h.imp_left Or.inl

lemma MixRate.mono {d : ℝ} (h : X.MixRate k R c) (hle : c ≤ d) : X.MixRate k R d :=
  h.imp (fun hr => hr.mono hle) (fun hf => hf.mono hle)

variable (X)
theorem assemble_mix (v : V) (root : C.Piece → Finset V) (cost : C.Piece → ℝ)
    (hr : ∀ k, root k ⊆ {v}) (h : ∀ k, X.MixRate k (root k) (cost k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ ∑ k, cost k := by
  let T := univ.filter (fun k => ¬X.Rate k (root k) (cost k))
  have hf (k) (hk : k ∈ T) : X.ReadyFare k (root k) (cost k) := (h k).resolve_left (mem_filter.mp hk).2
  have ex (k) : ∃ (l : Option (X.Pivot k)) (P : V → Finset X.Wire), (l = none → Bundle P X.a X.b) ∧
      (k ∈ T → l = none) ∧ (k ∉ T →
      ∀ {I : Type} [Fintype I] (p : I → ℝ) (B : I → X.Wire → Bool),
        SiteLaw X.a X.b (fiber k) p B → (l = none → Equipped P (fiber k) p B) →
        (l ≠ none → ∀ i, ∃ e ∈ X.outs k, B i e = true) →
        ∃ m : I → Piece V, (∀ i, Local G X.a X.b (fiber k) (root k) X.level (B i) (m i)) ∧
          ∑ i, p i * (3 * length (m i)) ≤ cost k) := by
    by_cases hk : k ∈ T
    · exact ⟨none,fun _ => ∅,fun _ _ he => by simp at he,fun _ => rfl,fun hh => (hh hk).elim⟩
    have h₁ : X.Rate k (root k) (cost k) := by
      by_contra hn
      exact hk (mem_filter.mpr ⟨mem_univ _,hn⟩)
    obtain ⟨l,P,hP,hm⟩ := h₁.prepare
    exact ⟨l,P,hP,fun h => (hk h).elim,fun _ => @hm⟩
  choose L P hP hn hM using ex
  obtain ⟨J,inst,w,B,hw,hs,he,hl,hh,hm,hc⟩ := Batch.mix L P C.subcubic hP T hf hn
  have ha (k) : X.Fare k (root k) (cost k) J w (fun i d => B i (.inr d)) := by
    by_cases hk : k ∈ T
    · exact hc k hk
    obtain ⟨m,h₁,h₂⟩ := hM k hk w B (hl k hk) (hh k hk) (hm k hk)
    exact ⟨B,m,fun _ _ => rfl,fun i v _ => he i v,h₁,h₂⟩
  unfold Fare at ha
  choose B m ha he hm hp using ha
  let N (i : J) (k : C.Piece) := m k i
  have hn : (univ : Finset J).Nonempty := by
    by_contra! hn
    have ht := hs
    simp [hn] at ht
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => 3 * length (Assembly.total (N i))) hn
  refine ⟨_,Accounts.combine (owner:=part C.packing) (fun _ _ => mem_fiber) hr
    (fun k _ hx _ hy => X.level_eq k hx hy) (X.union_even ha he i) (N i)
    (fun k => X.union_local (hm k i)),?_⟩
  calc
    _ = (∑ j, w j) * (3 * length (Assembly.total (N i))) := by rw [hs,one_mul]
    _ ≤ ∑ j, w j * (3 * length (Assembly.total (N j))) := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi _ hj) (hw j)
    _ = ∑ k, ∑ j, w j * (3 * length (N j k)) := by
      simp only [Assembly.sum_length,mul_sum]
      exact sum_comm
    _ ≤ _ := sum_le_sum fun k _ => hp k

theorem finish_mix {T : Finset C.Piece} (h : X.Paid T) (v : V)
    (roots : C.Piece → Finset V) (price : C.Piece → ℝ)
    (hr : ∀ k ∉ T, roots k ⊆ {v})
    (hp : ∀ k ∉ T, X.MixRate k (roots k) (price k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ (∑ k ∈ T, base k) + ∑ k ∈ Tᶜ, price k := by
  let cost (k) := if k ∈ T then X.fee k else price k
  let root (k) := if k ∈ T then ∅ else roots k
  have hr' (k) : root k ⊆ {v} := by
    by_cases hk : k ∈ T
    · simp [root,hk]
    simpa [root,hk] using hr k hk
  have hp' (k) : X.MixRate k (root k) (cost k) := by
    by_cases hk : k ∈ T
    · apply Or.inl
      apply Or.inl
      simpa [pay,root,cost,hk] using h.1 k hk
    simpa [root,cost,hk] using hp k hk
  obtain ⟨t,ht,hh⟩ := X.assemble_mix v root cost hr' hp'
  refine ⟨t,ht,hh.trans ?_⟩
  rw [← sum_add_sum_compl T cost]
  apply add_le_add
  · exact le_trans (sum_le_sum fun k hk => (show cost k = X.fee k from ite_eq_left hk).le) h.2
  exact sum_le_sum fun k hk => (show cost k = price k from ite_eq_right (mem_compl.mp hk)).le

theorem combine_mix (r : C.Piece) {T : Finset C.Piece} (h : X.Paid T) (hr : r ∉ T)
    (v : V) (m : C.Piece → ℕ)
    (hp : ∀ k ∉ T, X.MixRate k (if k = r then {v} else ∅)
      (base k + 2 * m k - if k = r then 4 else 0)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ k, m k : ℕ) := by
  let price (k) := base k + 2 * m k - if k = r then (4 : ℝ) else 0
  obtain ⟨t,ht,hh⟩ := X.finish_mix h v (fun k => if k = r then {v} else ∅) price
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
