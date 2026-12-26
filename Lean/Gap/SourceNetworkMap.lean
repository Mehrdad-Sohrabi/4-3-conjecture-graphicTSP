import Gap.SourceWire

/-! The directed physical labels realize the suppressed kernel, with
the added closing edge as the only edge outside the subdivision. -/
noncomputable section
namespace Gap.Source.Chains
open Finset Labelled GraphicTSP Adaptive Slots
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {K : V → Prop} {p x : V}
variable (P : Chains G K E) (s t : Node K)

theorem wire_ends (e : E) :
    (P.frame s t).graph.ends (P.wire s t e) = (Pack.key (P.src (P.first e)),Pack.key (P.dst (P.first e))) :=
  (P.frame s t).ends _

theorem closing : (P.frame s t).graph.ends (P.dummy s t) = (Pack.key s,Pack.key t) :=
  (P.frame s t).ends _

def network : Network G (P.frame s t).graph (· ≠ P.dummy s t) (P.wire s t) where
  a := P.a
  d := P.b
  adj := P.adj
  base := index (K:=K)
  unique := index_unique
  full := by
    intro f hf i he
    obtain ⟨j,rfl⟩ := P.active s t _ hf
    change (P.frame s t).graph.Incident ((P.frame s t).num (some j)) i at he
    rw [MGraph.Incident,Pack.ends] at he
    rcases he with rfl|rfl
    · exact ⟨_,index_node (P.src j)⟩
    exact ⟨_,index_node (P.dst j)⟩
  nodes := by
    intro v q he
    obtain ⟨hi,rfl⟩ := node_index he
    exact ⟨Pack.mem _ _,P.wire_bij _ _ ⟨v,hi⟩⟩
  runs := P.runs s t
  first := by
    intro e i he
    obtain ⟨hi,rfl⟩ := node_index he
    rw [P.wire_ends,P.from_node e ⟨_,hi⟩ rfl]
  last := by
    intro e i he
    obtain ⟨hi,rfl⟩ := node_index he
    rw [P.wire_ends,P.to_node e ⟨_,hi⟩ rfl]
  inner := by
    intro v he
    have hn := off_node he
    exact ⟨P.next v hn,P.prev v hn,P.next_source _ _,P.prev_target _ _,
      (P.wire_eq s t).mpr (P.follow hn),(P.thru v hn).choose_spec.choose_spec.2.2⟩
  pos := P.pos
  increasing := fun e _ _ => P.step e

theorem degree (i : Node K) :
    (P.frame s t).graph.deg (Pack.key i) = (neigh G i.val).card + if s = i ∨ t = i then 1 else 0 := by
  let U := univ.filter (fun e => (P.frame s t).graph.Incident e (Pack.key i))
  have h : (↑(U.erase (P.dummy s t)) : Set (P.frame s t).graph.Edge) =
      {f | f ≠ P.dummy s t ∧ (P.frame s t).graph.Incident f (Pack.key i)} := by ext; simp [U,and_comm]
  have hn := (P.wire_bij s t i).ncard_eq
  rw [← h, Set.ncard_coe_finset, Set.ncard_coe_finset, P.number] at hn
  have hm : P.dummy s t ∈ U ↔ s = i ∨ t = i := by
    rw [show P.dummy s t ∈ U ↔ _ from mem_filter]; simp only [mem_univ,true_and,MGraph.Incident,P.closing,Pack.inj.eq_iff]
  change U.card = _
  rw [hn]
  split
  · exact (card_erase_add_one (hm.mpr ‹_›)).symm
  rw [erase_eq_of_notMem (mt hm.mp ‹_›),add_zero]

def start (G : SimpleGraph V) (p x : V) : Node (Core G p x) := ⟨p,.inl rfl⟩
def stop (G : SimpleGraph V) (p x : V) : Node (Core G p x) := ⟨x,.inr (.inl rfl)⟩

variable (Q : Chains G (Core G p x) E)
theorem cubic (h : Piece G p x) :
    (Q.frame (start G p x) (stop G p x)).graph.IsCubic := by
  intro v hv
  obtain ⟨i,rfl⟩ := Pack.onto _ _ hv
  rw [Q.degree]
  split
  · next hh =>
      rcases hh with rfl | rfl
      · exact congrArg (· + 1) h.left
      exact congrArg (· + 1) h.right
  next hh =>
    rw [add_zero]
    rcases i.property with h|h|h
    · exact (hh (.inl (Subtype.ext h.symm))).elim
    · exact (hh (.inr (Subtype.ext h.symm))).elim
    exact h

end Gap.Source.Chains
