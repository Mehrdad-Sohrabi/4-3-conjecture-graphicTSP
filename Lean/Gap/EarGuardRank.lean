import Gap.EarGuardActive
import Gap.SourceMixedRing

/-! # Every exit has a descending route to the same earlier root -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Contraction Accounts Cover
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K T U D : Finset C.Piece} {side : Edge C.packing G → Bool} {B J : Finset (Edge C.packing G)}
  {old new : Requests C.Piece (Edge C.packing G)}

def Outlet (k : C.Piece) := X.Down k ∧ 1 ≤ (X.outs k).card

lemma ranked_outlet (hr : Ranked C.mixed X.labels K side X.rank U B)
    (hc : X.Control U B) (ht : ∀ i ∈ U, ∀ j ∉ T, X.rank j < X.rank i)
    (hk : Private (Separation.graph C.exterior) Tᶜ K) :
    ∀ i ∈ U, X.Outlet i := by
  cases hr with
  | @one D q L hs hd =>
    obtain ⟨hdown,h₁,h₂,_⟩ := X.classify L hc hd
    intro k hm
    refine ⟨hdown _ hm,?_⟩
    by_cases hn : k = q.val
    · rw [hn,h₂];omega
    rw [h₁ _ hm hn]
  | @two D q L i hq hi hu hn hh hd =>
    obtain ⟨hdown,h₁,h₂,_⟩ := X.classify L hc hd
    intro k hm
    refine ⟨hdown _ hm,?_⟩
    by_cases hn : k = q.val
    · rw [hn,h₂];omega
    rw [h₁ _ hm hn]
  | @three k B he hh hf ha =>
    subst K
    obtain ⟨hdown,h₃⟩ := X.triple hc ht hk hf
    intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨hdown,by rw [h₃];omega⟩

lemma sorted_outlet (hs : Layer.Sorted (prescribed C.packing) C.mandatory C.mixed X.labels K side X.rank U B)
    (hc : X.Control U B) (he : ∀ i ∈ U, ∀ j ∉ T, X.rank j < X.rank i)
    (hk : Private (Separation.graph C.exterior) Tᶜ K) : ∀ i ∈ U, X.Outlet i := by
  cases hs with
  | tree Y hD hd =>
    intro k hm
    obtain ⟨i,hi⟩ := Y.below ⟨k,Y.used_sub hm⟩ hm
    let e : ↥X.labels := ⟨Y.edge i,hc.1 (Y.edge_mem _)⟩
    refine ⟨?_,card_pos.mpr ⟨.inr e,(X.outgoing_iff _).mpr ((X.external _ (Y.joins_edge i) (hd i)).1.trans hi)⟩⟩
    intro f ha hb
    obtain ⟨d,rfl,hk⟩ := X.outgoing_label k (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)
    obtain ⟨j,hj⟩ := Y.has_label (hc.2 d (hk.symm ▸ hm))
    have hj' : d = ⟨Y.edge j,hc.1 (Y.edge_mem _)⟩ := Subtype.ext hj.symm
    rw [hj']
    obtain ⟨h₁,h₂⟩ := X.external (hc.1 (Y.edge_mem j)) (Y.joins_edge j) (hd j)
    change X.rank (part C.packing (X.stop _)) < X.rank (part C.packing (X.start _))
    rw [h₁,h₂];exact hd _
  | ear hs hm => exact X.ranked_outlet hs hc he hk

theorem ordered_outlet (ht : Layer.Ordered (prescribed C.packing) C.mandatory C.mixed X.labels X.rank T old B)
    (hc : X.Control T B) : ∀ i ∈ T, X.Outlet i := by
  induction ht with
  | done => simp
  | @next T K U B J old new hk hs hr he _ ht ih =>
    change X.Control T (freshUnion B J) at hc
    rw [freshUnion_eq] at hc
    obtain ⟨h₁,h₂⟩ := X.control_stage hc hk hs ht
    intro i hi
    by_cases h : i ∈ U
    · exact X.sorted_outlet hr h₁ he hk _ h
    exact ih h₂ _ (mem_sdiff.mpr ⟨hi,h⟩)

variable {r k : C.Piece}

lemma earlier_away (h : ∀ i, i ≠ r → X.Outlet i) (i : C.Piece) (hi : X.rank i < X.rank k) :
    X.Away k i r := by
  induction i using WellFounded.induction (measure X.rank).wf with
  | h i ih =>
    by_cases he : i = r
    · rw [he];exact fun _ _ => Iff.rfl
    obtain ⟨hd,h₁⟩ := h i he
    obtain ⟨e,he⟩ := card_pos.mp h₁
    obtain ⟨d,rfl,ha⟩ := X.outgoing_label i he
    have hl := hd _ (mem_filter.mp he).2.1 (mem_filter.mp he).2.2
    change X.rank (part C.packing (X.stop d)) < X.rank (part C.packing (X.start d)) at hl
    rw [ha] at hl
    have hm := hl.trans hi
    have hj := X.directed d
    rw [ha] at hj
    exact X.propagate (ih _ hl hm) (fun h => hm.ne (congrArg X.rank h))
      (fun h => hi.ne (congrArg X.rank h)) d hj.symm

lemma linked_exits (h : ∀ i, i ≠ r → X.Outlet i) (h₀ : X.outs r = ∅) (k : C.Piece) :
    X.LinkedExits k := by
  have he (e) (he : e ∈ X.outs k) : X.Away k (C.owner (X.b e)) r := by
    have hn : k ≠ r := by rintro rfl;simp [h₀] at he
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    have hh := (h k hn).1 e ha hb
    unfold level at hh
    rw [mem_fiber.mp ha] at hh
    exact X.earlier_away h _ hh
  intro e he' d hd S hs
  exact (he e he' _ hs).trans (he d hd _ hs).symm

end Gap.Ear.Wiring
