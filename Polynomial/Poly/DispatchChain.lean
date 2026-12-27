import Poly.DispatchRanks

/-! # Verifying composition of any number of ear steps

The rank in a stage certificate is fixed by the printed answer before
later stages run. The suffix may use any global offset. -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP Finset Gap.Ear Gap.Ear.Wiring
open scoped Classical
attribute [local instance 2500] SetLike.instFintype

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {o : C.Piece} {T U K : Finset C.Piece}
    {B J : Finset (Edge C.packing G)}
    {old new : Requests C.Piece (Edge C.packing G)}
    {f : Method} {j : Job} {k : Patch} {bs : Bank}

def FixedStep (C : Cover G) (o : C.Piece) (T K U : Finset C.Piece)
    (B : Finset (Edge C.packing G)) (old new : Requests C.Piece (Edge C.packing G))
    (g : C.Piece → ℕ) : Prop :=
  ∀ F J, Prior C.exterior T F → Sprout.Run C.exterior (T \ U) new J → B ⊆ F → J ⊆ F →
    ∀ r : C.Piece → ℕ, (∀ i ∈ U, ∀ j ∈ U, (r i < r j ↔ g i < g j)) →
      (∀ i ∈ U, ∀ j ∉ T, r j < r i) →
        Sprout.Sorted (canExtend C) (prescribed C.packing) (rooted C o) C.mixed F K (old K) r U B ∧
          Layer.Records C.rail C.mixed F r T U ∧ ∀ i ∈ U, Layer.Detail C.rail o F r i

structure Chain (f : Method) (j : Job) (d : Record) (C : Cover G) (o : C.Piece)
    (T : Finset C.Piece) (old : Requests C.Piece (Edge C.packing G))
    (J : Finset (Edge C.packing G)) (bs : Bank) : Prop where
  run : Sprout.Run C.exterior T old J
  printed : ∀ e, e ∈ J ↔ code e ∈ keys f j bs
  inactive : ∀ i ∉ T, clock f j bs (name d C i) = 0
  positive : ∀ i ∈ T, 0 < clock f j bs (name d C i)
  order : ∀ F, Prior C.exterior T F → J ⊆ F → ∀ (r : C.Piece → ℕ) (m : ℕ),
    (∀ i ∉ T, r i ≤ m) → (∀ i ∈ T, r i = m + clock f j bs (name d C i)) →
    Sprout.Ordered (canExtend C) (prescribed C.packing) (rooted C o) C.mixed F r T old J ∧
       Layer.Logged C.rail C.mixed F r T ∧ ∀ i ∈ T, Layer.Detail C.rail o F r i

theorem Chain.nil : Chain f j d C o ∅ old ∅ [] := by
  refine ⟨.done _,by simp [keys],by simp [clock],by simp,?_⟩
  intro F _ _ r _ _ _
  exact ⟨.done _,by simp [Layer.Logged]⟩

theorem Chain.cons (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hs : Sprout.Stage C.exterior K U B old new)
    (ht : T = partSet d C k.1) (hu : U = partSet d C (play f j k).1)
    (hl : ∀ e, e ∈ B ↔ code e ∈ (play f j k).2.1)
    (hf : FixedStep C o T K U B old new (fun i => localRank (play f j k) (name d C i)))
    (h : Chain f j d C o (T \ U) new J bs) :
    Chain f j d C o T old (B ∪ J) (k :: bs) := by
  let ans := play f j k
  let tick := fun i => clock f j bs (name d C i)
  let value := fun i => clock f j (k::bs) (name d C i)
  let g := fun i => localRank ans (name d C i)
  have t (i) : name d C i ∈ k.1 ↔ i ∈ T := by rw [ht,partSet,in_decode]
  have u (i) : name d C i ∈ ans.1 ↔ i ∈ U := by rw [hu,partSet,in_decode]
  have sub := hs.sub.trans hk.sub_compl
  have eq (i) : value i = inc k.1 ans (name d C i) + tick i := by simp [value,tick,clock,ans]
  have early (i) (hi : i ∉ T) : value i = 0 := by
    have hz : tick i = 0 := h.inactive i (by simp [hi])
    rw [eq,hz]; simp [inc,t,hi]
  have now (i) (hi : i ∈ U) : value i = g i + 1 := by
    have hz : tick i = 0 := h.inactive i (by simp [hi])
    rw [eq,hz];simp [inc,t,u,hi,sub hi,g]
  have later (i) (hi : i ∈ T \ U) : value i = ans.2.2.1.sum + 2 + tick i := by
    rw [eq]; simp [inc,t,u,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]
  refine ⟨?_,?_,early,?_,?_⟩
  · convert Sprout.Run.next hk hs h.run using 1
    ext; simp
  · simp [keys,hl,h.printed]
  · intro i hi
    change 0 < value i
    by_cases a : i ∈ U
    · rw [now i a];omega
    rw [later i (mem_sdiff.mpr ⟨hi,a⟩)];omega
  intro F hp hsub r m he hm
  have hn (i) (hi : i ∈ U) : r i = m + (g i + 1) :=
    (hm i (sub hi)).trans (congrArg (m + ·) (now i hi))
  have prior (i) (hi : i ∈ U) (x) (hx : x ∉ T) : r x < r i := by
    rw [hn i hi]; have := he x hx; omega
  have hb := subset_union_left.trans hsub
  have hj := subset_union_right.trans hsub
  obtain ⟨ho,hr,hd⟩ := hf F J hp h.run hb hj r
    (fun i hi x hx => by simp [hn i hi,hn x hx,g,ans]) prior
  have shift (i) (hi : i ∉ T \ U) : r i ≤ m + (ans.2.2.1.sum+2) := by
    by_cases a : i ∈ U
    · have hg : g i ≤ ans.2.2.1.sum := rank_le _ _
      rw [hn i a];omega
    have := he i (fun hh => hi (mem_sdiff.mpr ⟨hh,a⟩)); omega
  obtain ⟨h₁,h₂,h₃⟩ := h.order F (Sprout.advance hp hk hs hb) hj r _ shift
    (fun i hi => (hm i (mem_sdiff.mp hi).1).trans
      ((congrArg (m + ·) (later i hi)).trans (Nat.add_assoc _ _ _).symm))
  refine ⟨?_,?_,?_⟩
  · convert Sprout.Ordered.next hk hs ho prior (Sprout.Run.disjoint hk hs h.run) h₁ using 1
    ext; simp
  · intro x hx y hxy
    by_cases h₄ : x ∈ U
    · by_cases h₅ : y ∈ T \ U
      · exact (h₂ y h₅ x hxy.symm).symm
      exact hr x h₄ y (by simp only [mem_sdiff] at h₅;tauto) hxy
    exact h₂ x (mem_sdiff.mpr ⟨hx,h₄⟩) _ hxy
  intro i hi
  by_cases a : i ∈ U
  · exact hd i a
  exact h₃ i (mem_sdiff.mpr ⟨hi,a⟩)

end Poly.Layout.Dispatch
