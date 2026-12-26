import Gap.PivotEquation

/-! # Registering an arbitrary set of two-exit cycles alongside the usual requests -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

variable (L : ∀ k, Option (X.Pivot k))
    (P : Member M → V → Finset X.Wire)

namespace Batch

def source (e : X.Wire) : V :=
  if part M (X.a e) = part M (X.b e) then X.a e
  else (L (part M (X.a e))).elim (X.a e) (fun l => X.a l.e)

lemma valid : X.Redirect (source L) := by
  refine ⟨fun e => ?_,fun e he => by simp [source,he]⟩
  unfold source
  split
  · rfl
  cases L (part M (X.a e)) with
  | none => rfl
  | some l => exact mem_fiber.mp l.left

lemma out {e : X.Wire} (he : e ∈ X.outs k) :
    source L e = (L k).elim (X.a e) (fun l => X.a l.e) := by
  obtain ⟨_,ha,hb⟩ := mem_filter.mp he
  rw [mem_fiber] at ha hb
  unfold source
  have hne : part M (X.a e) ≠ part M (X.b e) := fun hh => hb (hh.symm.trans ha)
  rw [ite_eq_right hne]
  subst k
  rfl

lemma moved {l : X.Pivot k} (hl : L k = some l) : l.Moved (source L) := by
  intro e he
  rw [out L he,hl]
  rfl

lemma unchanged (hl : L k = none) : ∀ e ∈ X.outs k, source L e = X.a e := by
  intro e he
  rw [out L he,hl]
  rfl

def requests (k : Member M) :=
  (L k).elim (P k) (fun l => l.request (source L))

lemma register (hc : Subcubic M)
    (hp : ∀ k, L k = none → Bundle (P k) X.a X.b) :
    Bundle (fun v => requests L P (part M v) v) (source L) X.b := by
  intro v
  let k := part M v
  change (requests L P k v).Nonempty → _
  cases hl : L k with
  | none =>
    have hf := (valid L).still (show v ∈ fiber k from mem_fiber.mpr rfl) (unchanged L hl)
    have he : requests L P k = P k := by rw [requests,hl];rfl
    have heq : inc (source L) X.b v = inc X.a X.b v := by simp only [inc,hf]
    change (requests L P k v).Nonempty → requests L P k v ⊆ _ ∧
      Safe _ _ _ (fun e => decide (e ∈ requests L P k v))
    rw [he,heq]
    exact fun h => ⟨(hp k hl v h).1,(valid L).lift_safe hc hf (hp k hl v h).2⟩
  | some l =>
    have he : requests L P k = l.request (source L) := by rw [requests,hl];rfl
    change (requests L P k v).Nonempty → requests L P k v ⊆ _ ∧
      Safe _ _ _ (fun e => decide (e ∈ requests L P k v))
    rw [he]
    exact l.legal (valid L) hc (moved L hl) v

end Batch
end Gap.Ear.Wiring
