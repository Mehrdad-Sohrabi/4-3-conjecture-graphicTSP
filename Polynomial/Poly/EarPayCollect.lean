import Poly.EarPayRanked

/-! # Pool the actual nonroot ear charges across the complete run -/
namespace Poly.Layout.EarPay
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section


variable {K T U D : Finset C.Piece} {side : Edge C.packing M → Bool} {B J : Finset (Edge C.packing M)}
  {old new : Requests C.Piece (Edge C.packing M)} (o : C.Piece)

lemma sorted_balanced (hs : Sprout.Sorted (canExtend C) (Contraction.prescribed C.packing) (rooted C o) C.mixed X.labels K side X.rank U B)
    (hc : X.Control U B) (he : ∀ i ∈ U, ∀ j ∉ T, X.rank j < X.rank i)
    (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hp : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T)
    (h₀ : ∀ k ∈ U, Layer.Detail C.rail o X.labels X.rank k)
    (hl : ∀ i j, (Contraction.prescribed C.packing).Adj i j → Layer.Recorded C.rail C.mixed X.labels X.rank i j) :
    Balanced X U := by
  refine ⟨X.sorted_ordinary o hs hc he hk hp hy h₀ hl,?_⟩
  cases hs with
  | tree Y hD ha hZ hd =>
    have N : X.Branching Y U B := ⟨hD.sub,hZ,hc⟩
    apply settled
    intro k hm
    obtain ⟨hu,ho⟩ := mem_filter.mp hm
    exact .inl ⟨rfl,.inr (.inl (N.settled hD hk hp hy ha hd (h₀ _ hu) (hl k) hu))⟩
  | ear hs hm => exact ranked_settles hs hc he hk

theorem ordered_balanced (ht : Sprout.Ordered (canExtend C) (Contraction.prescribed C.packing) (rooted C o) C.mixed X.labels X.rank T old B)
    (hc : X.Control T B) (hp : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T)
    (h₀ : ∀ k ∈ T, Layer.Detail C.rail o X.labels X.rank k)
    (hl : ∀ i j, (Contraction.prescribed C.packing).Adj i j → Layer.Recorded C.rail C.mixed X.labels X.rank i j) :
    Balanced X T := by
  induction ht with
  | done => exact ⟨by simp [OrdinaryGroup],settled (by simp)⟩
  | @next T K U B J old new hk hs hr he _ ht ih =>
    change X.Control T (freshUnion B J) at hc
    rw [freshUnion_eq] at hc
    obtain ⟨h₁,h₂⟩ := X.control_settled o hc hk hs ht
    refine Balanced.join (hs.sub.trans hk.sub_compl)
      (sorted_balanced o hr h₁ he hk hp hy (fun i hi => h₀ _ (hk.sub_compl (hs.sub hi))) hl)
      (ih h₂ (Sprout.advance hp hk hs h₁.1) ?_ (fun i hi => h₀ _ (mem_sdiff.mp hi).1))
    obtain ⟨y,hy⟩ := hy
    exact ⟨y,by simp [hy]⟩

end
end Poly.Layout.EarPay
