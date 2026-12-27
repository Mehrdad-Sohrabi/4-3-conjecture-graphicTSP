import Gap.AdaptiveRedPrism

/-!
# The two-terminal strict inequality for physical ring members

For cubic sites on different rings the proof uses switches of the
deleted edges. The only configuration needing separate states is the
pair of triangles with three arms.
-/
noncomputable section
namespace Gap.Adaptive
open Finset Labelled Terminal Source Slots Shore Lines Contraction Ear.Wiring
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}

theorem Marked.strict {p a : V} {C : Finset V} (h : Marked G p a C F) : Strict G p a := by
  rcases h.alternatives p with hp|hp <;> rcases h.alternatives a with ha|ha
  · exact h.both_two hp ha
  · exact Marked.switch (h.rev.one ha hp)
  · exact h.one hp ha
  by_cases he : F.Reachable p a
  · exact h.same hp ha he
  by_cases hr : ∀ i ∈ C, F.Reachable p i ∨ F.Reachable a i
  · exact TwoRings.strict ⟨h,hp,ha,he,hr⟩
  push Not at hr
  obtain ⟨i,hi,h₁,h₂⟩ := hr
  exact h.outside hp ha hi h₁ h₂

namespace Member
variable {C : Cover G} {k : C.Piece} {p a : ↥(fiber k)}

/-- Equation (6) for the actual graph inside a ring member. -/
theorem strict (hk : C.RingMember k) (hn : ¬ C.Exceptional k) (hpa : p ≠ a)
    (hnc : ∃ i, (neigh (inside k) i).card = 3)
    (hcorn : ∀ i : ↥(fiber k), C.Corner i.val → i ≠ p → i ≠ a → (neigh (inside k) i).card = 3)
    (haway : ∀ S : Finset ↥(fiber k), p ∉ S → a ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → d (inside k) S ≠ 2) :
    Strict (inside k) p a :=
  (marked hk hn hpa hnc hcorn haway).strict

/-- A ring member with two distinct sites and no cubic vertices cannot
have all of its other corners cubic. -/
theorem automatic (hk : C.RingMember k) (hn : ¬ C.Exceptional k) (hpa : p ≠ a)
    (hcorn : ∀ i : ↥(fiber k), C.Corner i.val → i ≠ p → i ≠ a → (neigh (inside k) i).card = 3)
    (haway : ∀ S : Finset ↥(fiber k), p ∉ S → a ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → d (inside k) S ≠ 2) :
    Strict (inside k) p a := by
  apply strict hk hn hpa _ hcorn haway
  obtain ⟨i,hi,hc⟩ := hk
  let w : ↥(fiber k) := ⟨i,mem_fiber.mpr hi⟩
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < (neigh (red C k) w).card by
    rw [degree w hc];decide)
  have case' (j : ↥(fiber k)) (hj : C.Corner j.val) (hh : ∀ i, (neigh (inside k) i).card ≠ 3) :
      j = p ∨ j = a := by
    by_contra! hn'
    exact hh j (hcorn j hj hn'.1 hn'.2)
  by_contra! hh
  have eu := mem_neigh.mp hu
  have ev := mem_neigh.mp hv
  have hw := case' w hc hh
  have hu' := case' u ⟨w.val,mem_neigh.mpr (show C.F.Adj u.val w.val from eu.symm)⟩ hh
  have hv' := case' v ⟨w.val,mem_neigh.mpr (show C.F.Adj v.val w.val from ev.symm)⟩ hh
  have := eu.ne
  have := ev.ne
  grind

end Member
end Gap.Adaptive
