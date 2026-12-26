import Gap.EarProtect

/-! # Mixed attachment after arbitrary earlier work

On the earlier set both ranks and outgoing labels are unchanged.
Every unreached member is included in the new construction, with
the complete list of ordinary and unrestricted price guarantees.
-/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {T : Finset C.Piece} {O : Finset (Edge C.packing G)} {init : C.Piece → ℕ}

structure Advance (T : Finset C.Piece) (O : Finset (Edge C.packing G)) (init : C.Piece → ℕ) : Prop where
  included : O ⊆ X.labels
  ranks : ∀ i ∉ T, X.rank i = init i
  above : ∀ i ∈ T, ∀ j ∉ T, X.rank j < X.rank i
  starts : ∀ d : ↥X.labels, d.val ∈ O ↔ part C.packing (X.start d) ∉ T
  classified : X.Classified T
  protected_plain : X.Protected T

lemma Advance.outside (h : X.Advance T O init) (k : C.Piece) (hk : k ∉ T)
    (e : X.Wire) (he : e ∈ X.outs k) :
    ∃ d : ↥X.labels, e = .inr d ∧ d.val ∈ O ∧ part C.packing (X.start d) = k := by
  obtain ⟨d,rfl,hd⟩ := X.outgoing_label _ he
  exact ⟨d,rfl,(h.starts d).mpr (hd.symm ▸ hk),hd⟩

theorem Advance.combine (h : X.Advance T O init) (r : C.Piece) (hr : r ∉ T) (v : V)
    (m : C.Piece → ℕ)
    (hp : ∀ k ∉ T, GateCan G X.a X.b (fiber k) (if k = r then {v} else ∅)
      X.level (base k + 2 * m k - if k = r then 4 else 0)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) +
      2 * ((∑ k ∈ T, X.extra k) + ∑ k ∈ Tᶜ, m k : ℕ) := by
  let f (k) := if k ∈ T then X.extra k else m k
  have hf : (∑ k, f k) = (∑ k ∈ T, X.extra k) + ∑ k ∈ Tᶜ, m k := by
    rw [← sum_add_sum_compl T f]
    exact congrArg₂ (· + ·) (sum_congr rfl fun k hk => ite_eq_left hk)
      (sum_congr rfl fun k hk => ite_eq_right (mem_compl.mp hk))
  rw [← hf]
  refine X.combine r h.classified.1 (fun hx => hr (mem_filter.mp hx).1) v f ?_
  intro k hk
  by_cases hi : k ∈ T
  · have hn := ne_of_mem_of_not_mem hi hr
    have ho : ¬ C.Ordinary k := fun ho => hk (mem_filter.mpr ⟨hi,ho⟩)
    obtain ⟨hd,hl,hu⟩ := h.classified.2 k hi ho
    simp only [f,ite_eq_left hi,ite_eq_right hn,sub_zero]
    exact X.open_price k ho hd hl hu
  rw [show f k = m k from ite_eq_right hi]
  exact hp _ hi

end Gap.Ear.Wiring

namespace Gap.Cover
open Finset Ear Links Labelled Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)

theorem extend_mixed (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (T : Finset C.Piece) (O : Finset (Edge C.packing G)) (h : Earlier C.exterior T O)
    (ask : Requests C.Piece (Edge C.packing G)) (init : C.Piece → ℕ) :
    ∃ X : Wiring C.packing G, ∃ B, X.labels = O ∪ B ∧ Disjoint O B ∧
      (∃ old, Timed C.mixed X.labels X.rank T old B) ∧
      (∀ K, Private (Separation.graph C.exterior) Tᶜ K →
        Request C.exterior K (ask K) → RouteOut C.exterior K (ask K) B) ∧
      X.Advance T O init := by
  obtain ⟨r,hr⟩ := h.root
  have hR (x : C.Piece) (hx : x ∈ T) : Adequate (C.mixed x) :=
    C.mixed_adequate hg hn (r:=r) (ne_of_mem_of_not_mem hx hr)
  obtain ⟨old,hv,ha⟩ := extend_requests (host_access (hg.connected hn) h.root) hR ask
  obtain ⟨B,hB⟩ := follow Contraction.loopless hv hR (fun _ hk => C.mixed_plain hk)
  let F := O ∪ B
  have hO : O ⊆ F := subset_union_left
  have hB' : B ⊆ F := subset_union_right
  have H := h.bridgeless hB.trace.solid hO hB'
  obtain ⟨f,he,ht,hp⟩ := hB.assign hg (h.prior hO) H hB' init
  let X := placed C F H f
  change Timed C.mixed X.labels X.rank T old B at ht
  have hs (d : ↥X.labels) : d.val ∈ O ↔ part C.packing (X.start d) ∉ T := by
    have hd := X.directed d
    unfold Ends.joins at hd
    constructor
    · intro hd'
      have hh := h.old d.val hd'
      change (Ear.host C.packing G).a d.val ∉ T ∧ (Ear.host C.packing G).b d.val ∉ T at hh
      grind
    intro hh
    rcases mem_union.mp d.property with ho|hb
    · exact ho
    have hi := ht.trace.incident _ hb
    have hj : part C.packing (X.stop d) ∈ T := by grind
    exact ((X.lower d).not_gt (ht.above _ hj _ hh)).elim
  have hc : X.Control T B :=
    ⟨hB',fun d hd => (mem_union.mp d.property).resolve_left (fun hh => (hs d).mp hh hd)⟩
  refine ⟨X,B,rfl,disjoint_left.mpr ?_,⟨old,ht⟩,?_,hO,he,ht.above,hs,
    X.timed_classified ht hc,hp hc⟩
  · intro e ho hb
    exact (ht.trace.incident _ hb).elim (h.old _ ho).1 (h.old _ ho).2
  intro K hk hk'
  obtain ⟨_,⟨i,hi,_⟩,_⟩ := hk' true
  rw [← ha K hk']
  exact ht.trace.route hk ⟨i,hi⟩

end Gap.Cover
