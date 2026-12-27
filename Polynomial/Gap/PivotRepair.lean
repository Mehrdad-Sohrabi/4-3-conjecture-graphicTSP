import Gap.PivotBatch

/-! # Simultaneous repair on all redirected members, without resampling -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

variable (L : ∀ k, Option (X.Pivot k))
    (P : Member M → V → Finset X.Wire)

namespace Batch
variable {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}

lemma local_bits (hc : Subcubic M) (hw : SiteLaw (source L) X.b (fiber k) p B)
    (hh : Equipped (requests L P k) (fiber k) p B) :
    ∃ F : I → X.Wire → Bool, (∀ e, X.a e ∈ fiber k → Circle.Marginal p (fun i => F i e) (2/3)) ∧
      (∀ i v, v ∈ fiber k → (Even (marks X.a X.b (fiber k) (F i) v) ↔
        Even (Redirect.across X X.a v (B i)))) ∧ (L k = none → F = B) := by
  cases hl : L k with
  | none =>
    refine ⟨B,fun e he => hw.marginal _ (mem_fiber.mpr (((valid L).same e).trans (mem_fiber.mp he))),?_,fun _ => rfl⟩
    intro i v hv
    have hf := (valid L).still hv (unchanged L hl)
    rw [(valid L).balance hv (hw.even i v),Redirect.across_still hf]
  | some l =>
    have he : requests L P k = l.request (source L) := by rw [requests,hl];rfl
    rw [he] at hh
    obtain ⟨u,w,hu,hw',heq⟩ := l.adjusted (valid L) hw hh
    obtain ⟨D,hD⟩ := X.color_pattern l.left l.right l.two
    refine ⟨fun i e => if D e then u i else w i,?_,?_,by simp⟩
    · intro e _
      cases hx : D e
      · simpa only [hx,Bool.false_eq_true,ite_false] using hw'
      simpa only [hx,ite_true] using hu
    intro i v hv
    rw [hD _ _ v hv,l.target (valid L) hc (moved L hl) hw i v hv,heq i]

def restore (B : I → X.Wire → Bool) (F : Member M → I → X.Wire → Bool) (i : I) (e : X.Wire) :=
  if part M (X.a e) = part M (X.b e) then F (part M (X.a e)) i e else B i e

variable {F : Member M → I → X.Wire → Bool}

omit [Fintype I] in
lemma even_restore (hF : ∀ k i v, v ∈ fiber k →
      (Even (marks X.a X.b (fiber k) (F k i) v) ↔ Even (Redirect.across X X.a v (B i))))
    (i : I) (v : V) : Even ((inc X.a X.b v).filter fun e => restore (X:=X) B F i e).card := by
  have h₀ : X.Redirect X.a := ⟨fun _ => rfl,fun _ _ => rfl⟩
  let k := part M v
  have hv : v ∈ fiber k := mem_fiber.mpr rfl
  have hs : Redirect.across X X.a v (restore (X:=X) B F i) = Redirect.across X X.a v (B i) := by
    apply sum_congr rfl
    intro e _
    unfold restore
    split_ifs <;> grind
  have he : ∀ e ∈ X.insideAt k v, restore (X:=X) B F i e = F k i e := by
    intro e he
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    simp only [restore,mem_fiber.mp ha,mem_fiber.mp hb,ite_true]
  rw [h₀.split hv,Nat.even_add,hs,X.parity_match _ _ _ _ he]
  exact hF k i v hv

omit [Fintype I] in
lemma still_bit (hF : ∀ k, L k = none → F k = B) (hl : L k = none)
    (hv : v ∈ fiber k) {e : X.Wire} (he : e ∈ inc X.a X.b v) (i : I) :
    restore (X:=X) B F i e = B i e := by
  unfold restore
  split
  · rename_i hh
    have ha : part M (X.a e) = k := by
      have := mem_fiber.mp hv
      have := (mem_filter.mp he).2
      grind
    rw [ha,hF _ hl]
  rfl

end Batch
end Gap.Ear.Wiring
