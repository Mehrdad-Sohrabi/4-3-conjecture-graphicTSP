import Gap.JoinDualState
import Gap.EarDualSpend

/-! # Paying for a quiet shore and two reserved exits -/
noncomputable section
namespace Gap.Source.Dual
open Finset Sum Labelled Circle.Stem Slots Terminal Missing Gap.Source.Patch
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G H : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}
    {j k : E} {x y : ↥Z}

def Deferred (G : SimpleGraph V) (L : Exterior X V D) (p a : V) (d e : D) (Z : Finset V) :
    Demand D :=
  fun I _ w C => (∀ i, ∀ v ∈ Z, Even (L.load (C i) v)) →
    ∃ M : I → V → V → ℕ,
      (∀ i, BothOutcome G L p a (C i) (M i)) ∧
      (∑ i, w i * (length (M i) + Circle.reserved (C i e) + Circle.reserved (C i d))) ≤
        4 * (Fintype.card V : ℝ) / 3

theorem patch_law (h : Dual H c p a A B f) (hle : H ≤ G) (hc : c ∈ Z) (hp : p ∉ Z) (ha : a ∉ Z) (hlk : L.Linked p a)
    (hj : A j ∈ Z) (hj' : B j ∉ Z) (hlow : ∀ i ∈ Z, f (A j) ≤ f i)
    (hcut : crossing A B Z = {j,k}) (hne : j ≠ k)
    (hx : tip A B Z j x.val) (hy : tip A B Z k y.val) (hxy : x ≠ y)
    (hs : Strict (Blocks.part G Z) x y) (e : D) :
    Program L.a L.b L.z (Deferred G L p a d e Z) := by
  have count : ∀ i ∈ blocked (X:=X) A Z,
      ((inc (L.tail A) (L.head B) i).filter fun e => marked A i e).card = 2 := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    rw [marked_set,card_image_of_injective _ Sum.inr_injective]
    exact (mem_filter.mp hv).2
  have hu : Uniform A B := by
    intro P hc i j
    apply h.region.constant P
    intro u v hh had
    obtain ⟨e,he⟩ := h.complete u v hh had
    specialize hc e
    grind
  apply Program.install L A B hu (blocked A Z) (marked A)
    (by simp [blocked,pairs]) (h.expanded_loopless L) (h.expanded_safe hlk) (h.split_outside hlk hc) count
  intro I inst w C _ h₂ h₃ h₄ he
  obtain ⟨m,n,hm,hn,hl⟩ := hs
  rw [Fintype.card_coe] at hl
  let R := feeBit A Z j
  let U := fun i => C i ∘ (inr : E → D ⊕ E)
  let W := fun i => Blocks.extend (Missing.state m n (C i (inr j)))
  let M := fun i => matrix A B (strip A B Z (copies R (U i)))
  refine ⟨fun i => W i + M i,fun i => h.patched hle _ (h₃ i) hj hj' hlow hcut hne hx hy hxy
    (he i) hm hn,?_⟩
  have hm' : (∑ i, w i * (3 * length (M i))) ≤ 4 * ((Fintype.card V : ℝ) - Z.card) - 2 :=
    (retained_mean R w U h₂ (fun e => h₄ (inr e))).le.trans (h.spend hc hp ha hj hj' hne hcut)
  have hw : (∑ i, w i * (3 * length (W i))) ≤ 4 * (Z.card : ℝ) - 6 :=
    state_mean hl w _ h₂ (h₄ (inr j))
  have he' := mean_reserved h₂ (h₄ (inl e))
  have hd := mean_reserved h₂ (h₄ (inl d))
  simp_rw [mul_left_comm (w _) 3,← mul_sum] at hm' hw he' hd
  simp only [Function.comp_apply,sum_length,mul_add,sum_add_distrib]
  linarith

end Gap.Source.Dual
