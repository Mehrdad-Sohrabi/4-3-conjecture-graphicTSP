import Gap.EarAttachment

/-! # Ranks before the parity draw

On a two-center ear the first center reserves its edge to the second.
Every outgoing edge strictly decreases rank. Each stage appends members
above all earlier ranks and leaves earlier ranks intact.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {K T H U D : Finset V}
  {side : E → Bool} {F J B : Finset E} {R : Rims L} {old new : Requests V E} {q : ↥D}

namespace Course
variable (C : Course L K D side q)

lemma head_inj (i j : C.Index) (hi : C.head i ∈ K) (he : C.head i = C.head j) : i = j := by
  have hn : C.stop i ≠ none := fun h => (C.head_none i).mp h hi
  have hh : C.stop i = C.stop j := (C.view_head i).symm.trans (he.symm ▸ C.view_head j)
  change project none (target _ _ _ i) ≠ none at hn
  change project none (target _ _ _ i) = project none (target _ _ _ j) at hh
  apply C.turn.targets
  cases h : target (some (some q)) C.p C.r i <;> cases h' : target (some (some q)) C.p C.r j <;>
    simp [h,h',project] at hn hh ⊢ <;> grind

def height (x : V) := level (some q) C.p C.r (view D x)

lemma height_down (i : C.Index) : C.height (C.head i) < C.height (C.tail i) := by
  unfold height
  rw [C.view_head,C.view_tail]
  exact C.net.down i

lemma head_before (i : C.Index) : C.height (C.head i) < C.height q.val := by
  apply lt_of_lt_of_le (C.height_down i)
  unfold height level
  rw [view_mem q.property]
  change rank (some (some q)) C.p C.r _ ≤ rank (some (some q)) C.p C.r (some (some q))
  simp only [rank,remaining,ite_true]
  split <;> omega

end Course

variable [Fintype E]

inductive Ranked (R : Rims L) (F : Finset E) (K : Finset V) (side : E → Bool)
    (r : V → ℕ) : Finset V → Finset E → Prop
  | one {D : Finset V} {q : ↥D} (C : Course L K D side q) (hs : ReadyOne F C (R q.val))
      (down : ∀ i, r (C.head i) < r (C.tail i)) : Ranked R F K side r C.used C.labels
  | two {D : Finset V} {q : ↥D} (C : Course L K D side q) (i : C.Index)
      (ht : Three (R q.val)) (hi : C.tail i = q.val) (hu : C.head i ∈ C.used)
      (hne : C.head i ≠ q.val) (ht' : Three (R (C.head i)))
      (down : ∀ j, r (C.head j) < r (C.tail j)) : Ranked R F K side r C.used C.labels
  | three {q : V} {B : Finset E} (he : K = {q}) (ht : Three (R q)) (hf : Spokes L q (R q) B)
      (ha : ∀ p ∈ B.image (R q).port, Effective F (R q) p) : Ranked R F K side r K B

lemma Priced.local_rank (hp : Priced R F K side U B) :
    ∃ g : V → ℕ, ∀ r : V → ℕ,
      (∀ i ∈ U, ∀ j ∈ U, (r i < r j ↔ g i < g j)) →
      (∀ i ∈ U, ∀ j ∉ K, (graph L).Adj i j → r j < r i) → Ranked R F K side r U B := by
  cases hp with
  | one C h =>
    refine ⟨C.height,?_⟩
    intro r hs he
    refine .one C h ?_
    intro i
    by_cases hh : C.head i ∈ K
    · exact (hs _ (C.head_used i hh) _ (C.tail_mem i)).mpr (C.height_down i)
    exact he _ (C.tail_mem _) _ hh ⟨ne_of_mem_of_not_mem (C.sub (C.used_sub (C.tail_mem _))) hh,_,C.joins _⟩
  | @two D q C ht =>
    obtain ⟨h,i,hi,hu,hne,ht⟩ := ht
    refine ⟨C.height,?_⟩
    intro r hs he
    refine .two C i h hi hu hne ht ?_
    intro j
    by_cases hh : C.head j ∈ K
    · exact (hs _ (C.head_used j hh) _ (C.tail_mem j)).mpr (C.height_down j)
    exact he _ (C.tail_mem _) _ hh ⟨ne_of_mem_of_not_mem (C.sub (C.used_sub (C.tail_mem _))) hh,_,C.joins _⟩
  | three he ht hf ha => exact ⟨fun _ => 0,fun _ _ _ => .three he ht hf ha⟩

variable [Fintype V]

inductive Timed (R : Rims L) (F : Finset E) (r : V → ℕ) : Finset V → Requests V E → Finset E → Prop
  | done (old : Requests V E) : Timed R F r ∅ old ∅
  | next {T K U : Finset V} {B J : Finset E} {old new : Requests V E}
      (component : Private (graph L) Tᶜ K)
      (first : Step R K U B old new)
      (price : Ranked R F K (old K) r U B)
      (earlier : ∀ i ∈ U, ∀ j ∉ T, r j < r i)
      (disjoint : Disjoint B J)
      (rest : Timed R F r (T \ U) new J) : Timed R F r T old (B ∪ J)

theorem Ready.numbering (h : Ready R F T old J) (init : V → ℕ) :
    ∃ r : V → ℕ, (∀ i ∉ T, r i = init i) ∧ Timed R F r T old J := by
  induction h generalizing init with
  | done => exact ⟨init,fun _ _ => rfl,.done _⟩
  | @next T K U B J old new hk hs hp hd _ ih =>
    obtain ⟨g,hg⟩ := hp.local_rank
    let m := univ.sup init + 1
    let f (i) := if i ∈ U then m + g i else init i
    obtain ⟨r,hr,ht⟩ := ih f
    have hi (i) (h : i ∉ T) : r i = init i := by
      rw [hr _ (by simp [h])]
      exact ite_eq_right (mt (fun hm => hk.sub_compl (hs.sub hm)) h)
    have hu (i) (h : i ∈ U) : r i = m + g i := by
      rw [hr _ (by simp [h])]
      exact ite_eq_left h
    have prior (i) (h : i ∈ U) (j) (hj : j ∉ T) : r j < r i := by
      rw [hu _ h,hi _ hj]
      have hj' : init j ≤ univ.sup init := le_sup (s:=univ) (f:=init) (mem_univ j)
      unfold m
      omega
    refine ⟨r,hi,.next hk hs (hg r ?_ ?_) prior hd ht⟩
    · intro i h j hj
      simp [hu i h,hu j hj]
    intro i h j hj he
    exact prior _ h _ (mem_compl.mp ((hk.closed _ (hs.sub h) _ he).resolve_right hj))

theorem Attachment.numbering {O : Finset E} {ask : Requests V E} (h : Attachment R T O J ask)
    (init : V → ℕ) :
    ∃ r : V → ℕ, (∀ i ∉ T, r i = init i) ∧ ∃ old, Timed R (O ∪ J) r T old J := by
  obtain ⟨old,hr⟩ := h.ready
  obtain ⟨r,he,ht⟩ := hr.numbering init
  exact ⟨_,he,_,ht⟩

end Gap.Ear
