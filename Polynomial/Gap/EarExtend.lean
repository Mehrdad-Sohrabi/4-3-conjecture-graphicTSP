import Gap.EarAll

/-! # Ordinary attachment with physical prices

The earlier network may contain arbitrary members. Its starting ranks
are preserved. Exactly the new labels start on ordinary members in T.
Their local constructions are fixed before any parity law is drawn.
-/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  (X : Wiring M G) {T : Finset (Member M)}

structure Extension (T : Finset (Member M)) (O : Finset (Edge M G)) (init : Member M → ℕ) : Prop where
  included : O ⊆ X.labels
  ranks : ∀ i ∉ T, X.rank i = init i
  above : ∀ i ∈ T, ∀ j ∉ T, X.rank j < X.rank i
  starts : ∀ d : ↥X.labels, d.val ∈ O ↔ part M (X.start d) ∉ T
  paid : X.Paid T

/-- The added labels do not consume exits at any already reached member. -/
lemma Extension.outside {O : Finset (Edge M G)} {init : Member M → ℕ}
    (h : X.Extension T O init) (k : Member M) (hk : k ∉ T) (e : X.Wire) (he : e ∈ X.outs k) :
    ∃ d : ↥X.labels, e = .inr d ∧ d.val ∈ O ∧ part M (X.start d) = k := by
  obtain ⟨d,rfl,hd⟩ := X.outgoing_label _ he
  exact ⟨d,rfl,(h.starts d).mpr (hd.symm ▸ hk),hd⟩

/-- Combining reached prices with the ear charges uses a single parity sample. -/
theorem complete (h : X.Paid T) (v : V)
    (roots : Member M → Finset V) (price : Member M → ℝ)
    (hr : ∀ k ∉ T, roots k ⊆ {v})
    (hp : ∀ k ∉ T, GateCan G X.a X.b (fiber k) (roots k) X.level (price k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ (∑ k ∈ T, base k) + ∑ k ∈ Tᶜ, price k := by
  let cost (k) := if k ∈ T then X.fee k else price k
  let root (k) := if k ∈ T then ∅ else roots k
  have hr' (k) : root k ⊆ {v} := by
    by_cases hk : k ∈ T
    · simp [root,hk]
    simpa [root,hk] using hr k hk
  have hp' (k) : GateCan G X.a X.b (fiber k) (root k) X.level (cost k) := by
    by_cases hk : k ∈ T
    · simpa [pay,root,cost,hk] using h.1 k hk
    simpa [root,cost,hk] using hp k hk
  obtain ⟨t,ht,hh⟩ := Accounts.simultaneous (owner:=part M) (cell:=fiber)
    (root:=root) (base:=v) (rank:=X.level) (fun _ _ => mem_fiber)
    hr' (fun A i hi j hj => X.level_eq A hi hj)
    (fun e => (X.physical e).ne) X.expanded cost hp'
  refine ⟨t,ht,hh.trans ?_⟩
  rw [← sum_add_sum_compl T cost]
  apply add_le_add
  · exact le_trans (sum_le_sum fun k hk => (show cost k = X.fee k from ite_eq_left hk).le) h.2
  exact sum_le_sum fun k hk => (show cost k = price k from ite_eq_right (mem_compl.mp hk)).le

theorem root_completion (k : Member M) (h : X.Paid ({k}ᶜ)) (v : V) (δ : ℝ)
    (hp : GateCan G X.a X.b (fiber k) {v} X.level (base k - 4 + δ)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + δ := by
  obtain ⟨t,ht,hh⟩ := X.complete h v (fun _ => {v}) (fun _ => base k - 4 + δ)
    (fun _ _ => Subset.rfl) (fun j hj => by rw [show j = k by simpa using hj];exact hp)
  have he : ∑ j : Member M, base j = 4 * (Fintype.card V : ℝ) := by
    simp only [base,← mul_sum,← Nat.cast_sum,fiber,card_filter]
    rw [sum_comm]
    simp
  rw [compl_compl,sum_singleton] at hh
  have hs := sum_compl_add_sum ({k} : Finset (Member M)) base
  rw [sum_singleton,he] at hs
  exact ⟨t,ht,by linarith⟩

end Gap.Ear.Wiring

namespace Gap.Cover
open Finset Ear Links Labelled Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)

theorem extend_ordinary (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (T : Finset C.Piece) (ho : ∀ k ∈ T, C.Ordinary k)
    (O : Finset (Edge C.packing G)) (h : Earlier C.exterior T O)
    (ask : Requests C.Piece (Edge C.packing G)) (init : C.Piece → ℕ) :
    ∃ X : Wiring C.packing G, ∃ B, Attachment C.coordinates T O B ask ∧
      X.labels = O ∪ B ∧ X.Extension T O init := by
  obtain ⟨B,hB⟩ := C.ordinary_attachment hg hn T ho O h ask
  obtain ⟨r,he,old,ht⟩ := hB.numbering init
  have hb := hB.bridgeless
  change Timed C.coordinates (Wiring.freshUnion O B) r T old B at ht
  change noBridge (startF C.exterior (Wiring.freshUnion O B)) (stopF C.exterior (Wiring.freshUnion O B)) at hb
  rw [Wiring.freshUnion_eq] at ht hb
  let X : Wiring C.packing G := ⟨O ∪ B,r,C.packing_host,hb⟩
  change Timed C.coordinates X.labels X.rank T old B at ht
  have hs (d : ↥X.labels) : d.val ∈ O ↔ part C.packing (X.start d) ∉ T := by
    have hd := X.directed d
    unfold Ends.joins at hd
    constructor
    · intro hd'
      have he := h.old d.val hd'
      change (Ear.host C.packing G).a d.val ∉ T ∧ (Ear.host C.packing G).b d.val ∉ T at he
      grind
    intro hh
    rcases mem_union.mp d.property with ho|hb
    · exact ho
    have hi := ht.trace.incident _ hb
    have hj : part C.packing (X.stop d) ∈ T := by grind
    exact ((X.lower d).not_gt (ht.above _ hj _ hh)).elim
  refine ⟨X,B,hB,rfl,subset_union_left,he,ht.above,hs,?_⟩
  exact X.timed_paid_on (X.ordinary_rules_on ho) Subset.rfl ht
    ⟨subset_union_right,fun d hd => (mem_union.mp d.property).resolve_left (fun hh => (hs d).mp hh hd)⟩

end Gap.Cover
