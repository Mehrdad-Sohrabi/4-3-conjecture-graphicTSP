import Gap.JoinBoundary

/-! # Simultaneous sampling on the partially expanded graph -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly _root_.Gap.Collapse
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M}

namespace Hybrid
variable (H : Hybrid X)

open Source

lemma solid : noBridge H.l H.r :=
  H.orient.solid (split_bundles H.P H.A X.b H.dir.loopless H.safe H.dir.solid)

lemma retains {e : Missing.Label H.P} (he : part M (H.a e).1 ∉ H.T) :
    H.fold (H.a e) ≠ H.fold (H.b e) :=
  fun hh => loopless H.P H.A X.b H.dir.loopless e ((H.independent he _).mp hh.symm).symm

def projectBits (C : H.Edge → Bool) (e : X.Wire) :=
  liftBits H.a H.b H.fold C (.inl e)

lemma quoted (C : H.Edge → Bool) (d : ↥X.labels) :
    H.projectBits C (.inr d) = C (H.embed d) := by
  unfold projectBits liftBits
  split
  · rfl
  · exact (absurd (H.embed d).property (by assumption))

theorem collect (root : Member M → Finset V) (cost : Member M → ℝ)
    (hr : ∀ k ∈ H.T, X.ReadyFare k (root k) (cost k)) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (B : I → X.Wire → Bool),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i v, part M v ∉ H.T → Even (chosen H.A X.b (B i) v)) ∧
      (∀ e, part M (X.a e) ∉ H.T → (∑ i, if B i e then w i else 0) = 2/3) ∧
      (∀ k ∉ H.T, Equipped H.P (fiber k) w B) ∧
      ∀ k ∈ H.T, X.Fare k (root k) (cost k) I w (fun i d => B i (.inr d)) := by
  let Q (k) := Assessed X.firstEnd X.lastEnd (X.Fare k (root k) (cost k))
  obtain ⟨I,f,w,C,hw,hl,hc⟩ := Mobile.collect (Q:=Q) hr H.l H.r
    (⟨Sum.inr,Sum.inr_injective⟩ : Member M ↪ Point M) H.embed H.orient.loopless H.solid
    (fun k hk => H.station hk)
  let D (i) := liftBits H.a H.b H.fold (C i)
  have hv (i : I) : Source.Valid H.l H.r (C i) := fun v =>
    ⟨hl.even i v,hl.saturated i (hw i) v⟩
  have ha (i) (v) (hn : part M v ∉ H.T) : AtSite H.P H.A X.b (D i) v := fun t =>
    H.orient.local_valid (loopless H.P H.A X.b H.dir.loopless) (hv i) (v,t) (H.independent hn)
  have hm (e) (he : part M (H.a e).1 ∉ H.T) :
      (∑ i, if D i e then w i else 0) = 2/3 := by
    simp only [D,liftBits,dite_eq_left (H.retains he)]
    exact hl.marginal _
  refine ⟨I,f,w,fun i => H.projectBits (C i),hw,hl.prob,?_,?_,?_,?_⟩
  · exact fun i v h => project_at H.P H.A X.b H.dir.loopless _ _ (ha i v h)
  · intro e he
    apply hm (.inl e)
    change part M (H.A e) ∉ H.T
    rwa [H.dir.same]
  · intro k hk
    constructor
    · intro i v h h₂
      exact selected_at H.P H.A X.b H.safe (D i) v
        (ha i v (by rwa [mem_fiber.mp h])) (card_pos.mp (by omega)) h₂
    intro v h hne
    have hn : part M v ∉ H.T := by rwa [mem_fiber.mp h]
    apply Eq.trans _ (hm (.inr ⟨v,hne⟩) hn)
    refine sum_congr rfl fun i _ => ?_
    rw [← flag_at H.P H.A X.b H.safe (D i) v (ha i v hn) hne]
    rfl
  intro k hk
  simp only [H.quoted]
  exact hc k hk hw (H.outer hl)

end Hybrid
end Gap.Ear.Wiring

