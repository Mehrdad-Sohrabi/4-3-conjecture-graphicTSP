import Gap.JoinResidual
import Gap.EarSproutGroup

/-! # Every nonordinary member of the computed layout has classified exits -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Contraction Accounts Sprout
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K T U D : Finset C.Piece} {side : Edge C.packing G → Bool} {B J : Finset (Edge C.packing G)}
  {old new : Requests C.Piece (Edge C.packing G)}
  {W E : Type} [Fintype W] [Fintype E] {r k : C.Piece} (o : C.Piece)
  {P : Layer.Plan C.exterior K D side (rooted C o) (prescribed C.packing) r}
  {Y : Layer.Frame P W E}

def OrdinaryGroup (U : Finset C.Piece) :=
  ∀ k ∈ U, ¬C.Ordinary k → X.Admissible k

lemma ordinary_join (hu : U ⊆ T) (h : X.OrdinaryGroup U) (h' : X.OrdinaryGroup (T \ U)) :
    X.OrdinaryGroup T := by
  intro k hk ho
  by_cases hh : k ∈ U
  · exact h _ hh ho
  exact h' _ (mem_sdiff.mpr ⟨hk,hh⟩) ho

lemma sorted_ordinary (hs : Sprout.Sorted (canExtend C) (prescribed C.packing) (rooted C o) C.mixed X.labels K side X.rank U B)
    (hc : X.Control U B) (he : ∀ i ∈ U, ∀ j ∉ T, X.rank j < X.rank i)
    (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hp : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T)
    (h₀ : ∀ k ∈ U, Layer.Detail C.rail o X.labels X.rank k)
    (hl : ∀ i j, (prescribed C.packing).Adj i j → Layer.Recorded C.rail C.mixed X.labels X.rank i j) :
    X.OrdinaryGroup U := by
  cases hs with
  | tree Y hD ha hZ hd =>
    have M : X.Branching Y U B := ⟨hD.sub,hZ,hc⟩
    exact fun k hm _ =>
      M.settled hD hk hp hy ha hd (h₀ _ hm) (hl k) hm
  | ear hs hm =>
    obtain ⟨_,h⟩ := X.ranked_classified hs hc he hk
    intro k hu ho
    have hp : ¬Contraction.Plain k := fun h => hm _ hu (.inl h)
    obtain ⟨hd,h₁,h₂⟩ := h k hu ho
    have hh := X.separate_ranked hs hc k hu ho hp
    exact .inl ⟨⟨hd,h₁,h₂,fun _ _ => .inr ⟨ho,hp,hh⟩⟩,fun _ _ => .inr hh⟩

theorem ordered_ordinary (ht : Sprout.Ordered (canExtend C) (prescribed C.packing) (rooted C o) C.mixed X.labels X.rank T old B)
    (hc : X.Control T B) (hp : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T)
    (h₀ : ∀ k ∈ T, Layer.Detail C.rail o X.labels X.rank k)
    (hl : ∀ i j, (prescribed C.packing).Adj i j → Layer.Recorded C.rail C.mixed X.labels X.rank i j) :
    X.OrdinaryGroup T := by
  induction ht with
  | done => simp [OrdinaryGroup]
  | @next T K U B J old new hk hs hr he _ ht ih =>
    change X.Control T (freshUnion B J) at hc
    rw [freshUnion_eq] at hc
    obtain ⟨h₁,h₂⟩ := X.control_settled o hc hk hs ht
    refine X.ordinary_join (hs.sub.trans hk.sub_compl)
      (X.sorted_ordinary o hr h₁ he hk hp hy (fun i hi => h₀ _ (hk.sub_compl (hs.sub hi))) hl)
      (ih h₂ (Sprout.advance hp hk hs h₁.1) ?_ (fun i hi => h₀ _ (mem_sdiff.mp hi).1))
    obtain ⟨y,hy⟩ := hy
    exact ⟨y,by simp [hy]⟩
end Gap.Ear.Wiring
