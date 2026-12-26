import Gap.PivotRequest

/-! # Restoring the original boundary parity after the auxiliary split -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

namespace Pivot
variable (L : X.Pivot k)
variable {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}

def incoming (C : X.Wire → Bool) := flag (X.insideAt k (X.a L.d)) C

lemma target (h : X.Redirect A) (hc : Subcubic M) (hm : L.Moved A)
    (hw : SiteLaw A X.b (fiber k) p B) (i : I) (v) (hv : v ∈ fiber k) :
    Even (Redirect.across X X.a v (B i)) ↔
      (B i L.d = L.incoming (B i) ∨ (v = X.a L.e ↔ v = X.a L.d)) := by
  have hf (f) (h₁ : f ∈ X.outs k) (h₂ : f ≠ L.d) : A f = X.a f := by
    rw [hm f h₁]
    rw [L.eq,mem_insert,mem_singleton] at h₁
    rw [h₁.resolve_right h₂]
  rw [h.change_tail hv L.last (hm _ L.last) hf,← h.balance hv (hw.even i v)]
  have hh := parity_two h.loopless (hw.even i) L.ne.symm
    (fun w hw hd he => L.quiet h hc hm w hw he hd) v
  unfold marks at hh
  rw [h.inner_eq,h.inner_eq] at hh
  change Odd (marks X.a X.b (fiber k) (B i) v) ↔ L.incoming (B i) = true ∧ _ at hh
  rw [← Nat.not_even_iff_odd] at hh
  have := L.ne
  cases hd : B i L.d <;> cases he : L.incoming (B i) <;> grind

lemma flag_pair (C : X.Wire → Bool) :
    C L.e = flag (X.outs k) C ↔ C L.d = false := by
  rw [L.eq,flag,card_filter,sum_insert (by simpa using L.diff : L.e ∉ ({L.d} : Finset X.Wire)),
    sum_singleton]
  cases C L.e <;> cases C L.d <;> decide

lemma adjusted (h : X.Redirect A) (hw : SiteLaw A X.b (fiber k) p B)
    (hh : Equipped (L.request A) (fiber k) p B) :
    ∃ u w : I → Bool, Circle.Marginal p u (2/3) ∧ Circle.Marginal p w (2/3) ∧
      ∀ i, u i = w i ↔ B i L.d = L.incoming (B i) := by
  by_cases ha : L.active A
  · refine ⟨fun i => B i L.d,fun i => L.incoming (B i),hw.marginal _ (mem_fiber.mpr ((h.same _).trans (mem_fiber.mp L.right))),?_,fun _ => Iff.rfl⟩
    have hf := hh.2 _ L.right
    rw [request,ite_eq_right L.ne.symm,ite_eq_left ⟨rfl,ha⟩] at hf
    exact hf (card_pos.mp (by rw [L.two _ L.right];decide))
  refine ⟨fun i => B i L.e,fun i => flag (X.outs k) (B i),hw.marginal _ (mem_fiber.mpr ((h.same _).trans (mem_fiber.mp L.left))),?_,?_⟩
  · have hf := hh.2 _ L.left
    rw [request,ite_eq_left rfl] at hf
    exact hf ⟨_,L.first⟩
  intro i
  have hz : Even ((X.insideAt k (X.a L.d)).filter fun e => B i e).card := by
    apply no_split_even h.loopless (hw.even i) _ ha
    rw [← h.inner_eq]
    exact filter_subset _ _
  have he : L.incoming (B i) = false := by
    rw [incoming,flag,decide_eq_false_iff_not,← Nat.not_even_iff_odd]
    exact not_not.mpr hz
  rw [he,L.flag_pair]

end Pivot
end Gap.Ear.Wiring
