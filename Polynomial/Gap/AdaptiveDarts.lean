import Gap.AdaptiveRedArm

/-! # Lifting a kernel colouring to the directed physical edges

At a vertex suppressed in the kernel the two outgoing signs differ.
At a retained vertex the outgoing signs agree. The dummy fixes the
signs at its two ends.
-/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP Obstruction Peripheral Flexible Policy Labelled Terminal Source Source.Chains Slots Shore
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G H : SimpleGraph V}
    {p a x y : V}

structure Darts (H : SimpleGraph V) (p a : V) (f : V → V → Bool) : Prop where
  rev : ∀ i j, H.Adj i j → f i j ≠ f j i
  turn : ∀ i j k, H.Adj i j → H.Adj i k → j ≠ k → (f i j = f i k ↔ Core H p a i)
  first : ∀ j, H.Adj p j → f p j = true
  last : ∀ j, H.Adj a j → f a j = false

namespace Darts
variable (P : Chains H (Core H p a) E)

lemma normalize (c : ℕ → Bool) (hc : Coloured P.closed.graph c) :
    ∃ f, Coloured P.closed.graph f ∧ f (Pack.key (start H p a)) = true ∧
      f (Pack.key (stop H p a)) = false := by
  have hh := hc.adj (show Joins P.edge (Pack.key (start H p a)) (Pack.key (stop H p a)) from
    .inl (P.closing _ _))
  by_cases he : c (Pack.key (start H p a)) = true
  · exact ⟨c,hc,he,by cases hz : c (Pack.key (stop H p a)) <;> grind⟩
  refine ⟨fun i => !(c i),fun e => ?_,by simp [he],by simp; grind⟩
  simpa using hc e

lemma lift (c : ℕ → Bool) (hc : Coloured P.closed.graph c)
    (hp : c (Pack.key (start H p a)) = true) (ha : c (Pack.key (stop H p a)) = false) :
    ∃ f, Darts H p a f := by
  let s (i) := if h : Core H p a i then c (Pack.key (⟨i,h⟩ : Node (Core H p a)))
    else c (Pack.key (P.src (P.first (P.next i h))))
  let f (i j) := if P.pos i < P.pos j then s i else !(s j)
  have val (e) : s (P.a e) = c (Pack.key (P.src (P.first e))) := by
    unfold s
    split
    · next h => rw [P.from_node e ⟨_,h⟩ rfl]
    next h => rw [P.next_eq h rfl]
  have edge (e) : f (P.a e) (P.b e) = s (P.a e) ∧ f (P.b e) (P.a e) = !(s (P.a e)) :=
    ⟨ite_eq_left (P.step e),ite_eq_right (not_lt.mpr (P.step e).le)⟩
  have core (i j) (hi : Core H p a i) (he : H.Adj i j) : f i j = s i := by
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := P.all _ _ he
    · exact (edge e).1
    rw [(edge e).2,val]
    have hh := hc (P.wire (start H p a) (stop H p a) e)
    change c ((P.frame _ _).graph.ends (P.wire _ _ e)).1 ≠
      c ((P.frame _ _).graph.ends (P.wire _ _ e)).2 at hh
    rw [P.wire_ends,P.to_node e ⟨_,hi⟩ rfl] at hh
    simp only at hh
    rw [show s (P.b e) = _ from dite_eq_left hi]
    exact Bool.not_eq_eq_eq_not.mpr (by grind)
  have flow (i j) (hi : ¬Core H p a i) (he : H.Adj i j) :
      (j = P.b (P.next i hi) ∧ f i j = s i) ∨
        (j = P.a (P.prev i hi) ∧ f i j = !(s i)) := by
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := P.all _ _ he
    · exact Or.inl ⟨by rw [P.next_eq hi rfl],(edge e).1⟩
    refine Or.inr ⟨by rw [P.prev_eq hi rfl],?_⟩
    rw [(edge e).2,val]
    have eq : s (P.b e) = c (Pack.key (P.src (P.first e))) := by
      unfold s
      rw [dite_eq_right hi,P.follow hi,P.prev_eq hi rfl]
    rw [eq]
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i j he
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := P.all _ _ he <;>
      rw [(edge e).1,(edge e).2] <;> simp
  · intro i j k he hf hjk
    by_cases hi : Core H p a i
    · exact iff_of_true ((core i j hi he).trans (core i k hi hf).symm) hi
    apply iff_of_false _ hi
    rcases flow i j hi he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rcases flow i k hi hf with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;> grind
  · intro j he
    rw [core _ _ (Or.inl rfl) he]
    unfold s
    rw [dite_eq_left (show Core H p a p from .inl rfl)]
    exact hp
  intro j he
  rw [core _ _ (Or.inr (.inl rfl)) he]
  unfold s
  rw [dite_eq_left (show Core H p a a from .inr (.inl rfl))]
  exact ha

lemma get (hd : Subcubic G) (hne : p ≠ a) (t : Trim G H p a x y)
    (hn : ¬ Strict G p a) : ∃ f, Darts H p a f := by
  obtain ⟨_,hc,h₁,h₂⟩ := t.red
  have hd' := Shore.down hd t.red.1
  obtain ⟨E,inst,⟨P⟩⟩ := build_chains (K:=Core H p a) hc hd' hne h₁ (.inl rfl)
    (.inr (.inl rfl)) (fun _ he => Or.inr (Or.inr he))
  have hg := Protected.regular P hne h₁ h₂
  have hv := Protected.valid P hg hc
  have hh : ¬ Policy.Feasible P.edge True := by
    intro hh
    apply hn
    apply t.back
    exact (P.network (start H p a) (stop H p a)).of_policy hg
      (.inl (P.closing _ _)) (index_node (start H p a)) (index_node (stop H p a)) hh
  obtain ⟨c,hc⟩ := Policy.colour hv hh
  obtain ⟨f,hf,hp,ha⟩ := normalize P c hc
  exact lift P f hf hp ha

end Darts
end Gap.Adaptive
