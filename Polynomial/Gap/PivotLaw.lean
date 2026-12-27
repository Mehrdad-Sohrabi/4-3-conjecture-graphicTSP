import Gap.PivotRepair

/-! # A common law with all requested remote pairs saturated -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

variable (L : ∀ k, Option (X.Pivot k))
    (P : Member M → V → Finset X.Wire)

namespace Batch

theorem law (hc : Subcubic M) (hp : ∀ k, L k = none → Bundle (P k) X.a X.b) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → X.Wire → Bool), Law X.a X.b p B ∧
      (∀ k, L k = none → Equipped (P k) (fiber k) p B) ∧
      (∀ k, L k ≠ none → ∀ i, ∃ e ∈ X.outs k, B i e = true) := by
  let Q (v : V) := requests L P (part M v) v
  obtain ⟨I,inst,p,B,hw,h₁,h₂⟩ := bundles Q _ _ (valid L).loopless (register L P hc hp) (valid L).solid
  have hh (k) : Equipped (requests L P k) (fiber k) p B := by
    constructor
    · intro i v hv
      rw [← mem_fiber.mp hv]
      exact h₁ i v
    intro v hv
    rw [← mem_fiber.mp hv]
    exact h₂ v
  choose F hm he hf using fun k => local_bits L P hc (hw.restrict _) (hh k)
  refine ⟨I,inst,p,restore (X:=X) B F,⟨hw.pos,hw.prob,even_restore he,?_⟩,?_,?_⟩
  · intro e
    by_cases h : part M (X.a e) = part M (X.b e)
    · simpa only [restore,ite_eq_left h] using (show (∑ i, if F (part M (X.a e)) i e then p i else 0) = 2 / 3 from hm _ e (mem_fiber.mpr rfl))
    simpa only [restore,ite_eq_right h] using hw.marginal e
  · intro k hl
    have ht := hh k
    rw [requests,hl] at ht
    change Equipped (P k) (fiber k) p B at ht
    constructor
    · intro i v hv hv'
      obtain ⟨e,he,he'⟩ := ht.1 i v hv hv'
      exact ⟨e,he,(still_bit L hf hl hv ((hp _ hl v ⟨_,he⟩).1 he) i).trans he'⟩
    intro v hv hv'
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) (ht.2 v hv hv')
    have hfl : flag (P k v) (restore (X:=X) B F i) = flag (P k v) (B i) := by
      unfold flag
      have hz : (P k v).filter (fun e => restore (X:=X) B F i e) =
          (P k v).filter (fun e => B i e) := by
        apply filter_congr
        intro e he
        rw [still_bit L hf hl hv ((hp _ hl v hv').1 he) i]
      rw [hz]
    rw [hfl]
  intro k hl i
  obtain ⟨l,hl⟩ := Option.ne_none_iff_exists'.mp hl
  have ht := (hh k).1 i _ l.left
  have hx : requests L P k (X.a l.e) = X.outs k := by
    rw [requests,hl]
    exact ite_eq_left rfl
  rw [hx] at ht
  obtain ⟨e,he,he'⟩ := ht l.size
  have hne : part M (X.a e) ≠ part M (X.b e) := by
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    exact fun h => hb (mem_fiber.mpr (h.symm.trans (mem_fiber.mp ha)))
  exact ⟨_,he,by rw [restore,ite_eq_right hne,he']⟩

end Batch
end Gap.Ear.Wiring
