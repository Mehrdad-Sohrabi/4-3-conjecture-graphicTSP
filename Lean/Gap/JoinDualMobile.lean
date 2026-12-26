import Gap.JoinDualLaw

/-! # Transferring the two-sink rule to any surrounding graph -/
noncomputable section
namespace Gap.Source.Dual
open Finset Sum Labelled Circle.Stem Slots Terminal Missing Gap.Source.Patch
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G H : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}
    {j k : E} {x y : ↥Z}

theorem patch_mobile (h : Dual H c p a A B f) (hle : H ≤ G) (hc : c ∈ Z) (hp : p ∉ Z) (hq : a ∉ Z) (hlk : L.Linked p a) (d : D)
    (hj : A j ∈ Z) (hj' : B j ∉ Z) (hlow : ∀ i ∈ Z, f (A j) ≤ f i)
    (hcut : crossing A B Z = {j,k}) (hne : j ≠ k)
    (hx : tip A B Z j x.val) (hy : tip A B Z k y.val) (hxy : x ≠ y)
    (hs : Strict (Blocks.part G Z) x y) (e : D) (ha : ∀ v ∈ Z, ¬L.Effective v) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Quote G L p a d e)) := by
  intro Y F fy dy ff l r z t hl hb hst
  have hr : Relay L l r z t := ⟨hst,hl,hb⟩
  apply Program.map (h.patch_law (d:=t d) hle hc hp hq (hr.linked hlk) hj hj' hlow hcut hne hx hy hxy hs (t e))
  intro I _ w C _ _ _ hm hw hlaw
  have hh (i) (v) (hv : v ∈ Z) : Even ((hr.network p).load (C i) v) := by
    rw [← hr.load _ p]
    exact Exterior.even_load (ha _ hv) (hlaw.even i)
  obtain ⟨M,hM,hfee⟩ := hm hh
  apply hr.quote _ _ _ _ hw hlaw
  refine ⟨true,true,M,?_,?_,?_,?_⟩
  · simp
  · simp
  · intro i
    have h₁ := hM i
    refine ⟨h₁.symm,h₁.supp,?_,h₁.parity,h₁.external,h₁.saturation⟩
    intro S hs' hp' ha'
    exact h₁.connected S hs' (fun hi => by have := (hp' hi).1;contradiction) (fun hi => by have := (ha' hi).1;contradiction)
  exact hfee

end Gap.Source.Dual
