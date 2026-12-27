import Gap.EarActive

/-! # Accounting on the ordered ear decomposition

The two adjacent odd centers can be priced separately. The earlier
center pays for one reserved outer edge. The other pays for a reserved
edge to it and an optional outer edge. The two budgets differ by one
unit in tripled prices, which cancels in their sum.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Labelled Accounts Missing Contraction
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {L : Ends V E} {R : Rims L} {r : V → ℕ} {F J : Finset E}
  {T : Finset V} {old : Requests V E}

lemma Timed.above (h : Timed R F r T old J) :
    ∀ i ∈ T, ∀ j ∉ T, r j < r i := by
  induction h with
  | done => simp
  | @next T K U B J old new hk hs hp he hd rest ih =>
    intro i hi j hj
    by_cases hu : i ∈ U
    · exact he _ hu _ hj
    exact ih _ (mem_sdiff.mpr ⟨hi,hu⟩) _ (by simp [hj])

lemma Timed.trace (h : Timed R F r T old J) : Trace R T old J := by
  induction h with
  | done => exact .done _
  | next hk hs _ _ _ _ ih => exact .next hk hs ih

omit [Fintype E] [Fintype V] in
lemma Course.has_label {K D : Finset V} {q : ↥D} {side : E → Bool} (C : Course L K D side q)
    {e : E} (he : e ∈ C.labels) : ∃ i, C.edge i = e := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact ⟨i,rfl⟩

namespace Wiring
variable {M G : SimpleGraph V} (X : Wiring M G)
  {k l : Member M} {D K A U : Finset (Member M)} {q : ↥D}
  {side : Edge M G → Bool} {B H : Finset (Edge M G)}
  {prev next : Requests (Member M) (Edge M G)}
  {W : Rims (Ear.host M G)}

def pay (k : Member M) (c : ℝ) := GateCan G X.a X.b (fiber k) ∅ X.level c

abbrev base (k : Member M) := 4 * ((fiber k).card : ℝ)

def fee (k : Member M) :=
  if X.pay k (base k - 1) then base k - 1 else
  if X.pay k (base k) then base k else base k + 1

lemma pay_fee {c : ℝ} (h : X.pay k c) (hc : c ≤ base k + 1) : X.pay k (X.fee k) := by
  unfold fee
  split
  · assumption
  split
  · assumption
  exact GateCan.mono h hc

lemma fee_low (h : X.pay k (base k - 1)) : X.fee k = base k - 1 := by simp [fee,h]

lemma fee_exact (h : X.pay k (base k)) : X.fee k ≤ base k := by
  unfold fee
  split_ifs <;> linarith

lemma fee_high (k : Member M) : X.fee k ≤ base k + 1 := by
  unfold fee
  split_ifs <;> linarith

def Paid (S : Finset (Member M)) :=
  (∀ k ∈ S, X.pay k (X.fee k)) ∧ (∑ k ∈ S, X.fee k) ≤ ∑ k ∈ S, base k

lemma paid_of (h : ∀ k ∈ U, X.pay k (base k)) : X.Paid U :=
  ⟨fun _ hk => X.pay_fee (h _ hk) (by linarith),sum_le_sum fun _ hk => X.fee_exact (h _ hk)⟩

lemma paid_join (h : X.Paid U) (g : X.Paid (A \ U)) (hu : U ⊆ A) : X.Paid A := by
  constructor
  · intro k hk
    by_cases hm : k ∈ U
    · exact h.1 _ hm
    exact g.1 _ (mem_sdiff.mpr ⟨hk,hm⟩)
  have hh := add_le_add g.2 h.2
  rwa [sum_sdiff hu,sum_sdiff hu] at hh

lemma paid_twin (hn : k ≠ l) (hk : X.pay k (base k + 1)) (hl : X.pay l (base l - 1)) :
    X.Paid {k,l} := by
  constructor
  · intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact X.pay_fee hk le_rfl
    rw [mem_singleton.mp h]
    exact X.pay_fee hl (by linarith)
  simp [hn,X.fee_low hl]
  linarith [X.fee_high k]

/-- Exactly the labels of this step can point out of its members. -/
def Control (A : Finset (Member M)) (B : Finset (Edge M G)) :=
  B ⊆ X.labels ∧ ∀ d : ↥X.labels, part M (X.start d) ∈ A → d.val ∈ B

lemma control_step (hc : X.Control A (B ∪ H)) (hk : Private (Separation.graph (Ear.host M G)) Aᶜ K)
    (hs : Step W K U B prev next) (ht : Timed W X.labels X.rank (A \ U) next H) :
    X.Control U B ∧ X.Control (A \ U) H := by
  have hw := hs.within.enlarge hs.sub hk
  refine ⟨⟨subset_union_left.trans hc.1,?_⟩,subset_union_right.trans hc.1,?_⟩
  · intro d hd
    rcases mem_union.mp (hc.2 d (hk.sub_compl (hs.sub hd))) with hb|hh
    · exact hb
    have hi := ht.trace.incident _ hh
    have hd' : part M (X.start d) ∉ A \ U := by simp [hd]
    have he := X.directed d
    have hj : part M (X.stop d) ∈ A \ U := by unfold Ends.joins at he; grind
    exact ((X.lower d).not_gt (ht.above _ hj _ hd')).elim
  intro d hd
  rcases mem_union.mp (hc.2 d (mem_sdiff.mp hd).1) with hb|hh
  · have he := X.directed d
    have he' := hw.early hb
    unfold Ends.joins at he
    grind
  exact hh

lemma course_out (C : Course (Ear.host M G) K D side q)
    (hc : X.Control C.used C.labels) (hd : ∀ i, X.rank (C.head i) < X.rank (C.tail i)) :
    ∃ w : C.Index → X.Wire, Function.Injective w ∧
      (∀ i, part M (X.a (w i)) = C.tail i ∧ part M (X.b (w i)) = C.head i) ∧
      (∀ x ∈ C.used, ∀ e, e ∈ X.outs x ↔ ∃ i, w i = e ∧ C.tail i = x) ∧
      (∀ x ∈ C.used, Descends X.a X.b (fiber x) X.level) ∧
      (∀ i, ∃ d : ↥X.labels, w i = .inr d ∧ d.val = C.edge i) := by
  let w (i : C.Index) : X.Wire := .inr ⟨C.edge i,hc.1 (C.edge_mem i)⟩
  have he (i : C.Index) : part M (X.a (w i)) = C.tail i ∧ part M (X.b (w i)) = C.head i :=
    X.external _ (C.joins i) (hd i)
  have mem (x) (hx : x ∈ C.used) (e) : e ∈ X.outs x ↔ ∃ i, w i = e ∧ C.tail i = x := by
    constructor
    · intro h
      obtain ⟨d,rfl,hd⟩ := X.outgoing_label _ h
      obtain ⟨i,hi⟩ := C.has_label (hc.2 d (by rw [hd];exact hx))
      have hw : w i = .inr d := congrArg Sum.inr (Subtype.ext hi)
      exact ⟨_,hw,(he i).1.symm.trans (by rw [hw];exact hd)⟩
    rintro ⟨i,rfl,rfl⟩
    exact (X.outgoing_iff _).mpr (he i).1
  refine ⟨w,fun _ _ hh => C.edge_inj (congrArg (fun d : ↥X.labels => d.val) (Sum.inr.inj hh)),he,mem,?_,
    fun i => ⟨_,rfl,rfl⟩⟩
  intro x hx e ha hb
  obtain ⟨i,rfl,_⟩ := (mem _ hx e).mp (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)
  unfold level
  rw [(he i).1,(he i).2]
  exact hd i

end Wiring
end Gap.Ear
