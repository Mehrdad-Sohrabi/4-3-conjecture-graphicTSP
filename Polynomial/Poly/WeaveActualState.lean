import Poly.WeaveActualGate

/-! # Both orders of the same terminal pair have the same parity requirement -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Poly.Weave Poly.Kernel Poly.Weave.Hybrid Gap.Labelled
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}
    {v : Fin n} {a b : ↥(fiber k)}

variable {l : Coupling.Law (List Bool)}

private theorem reversed (s : Bool) (x y z : ℕ) :
    Coupling.Multi.deficit s x y z = Coupling.Multi.deficit s y x z := by
  unfold Coupling.Multi.deficit
  rw [add_comm]

theorem reverse_state (hs : PairState (C:=C) k d w v l a b) :
    PairState (C:=C) k d w v l b a := by
  obtain ⟨s,hm,hp⟩ := hs
  refine ⟨s,hm,?_⟩
  intro i y hy
  have h := hp i y hy
  change Even (Coupling.Multi.deficit (s i) b.val.val a.val.val y.val +
    Weave.exitsAt (rowAt G d w v l i).2.2 y.val)
  rw [reversed]
  exact h

def TwoSites (X : Wiring C.packing G) (k : C.Piece) (a b : ↥(fiber k)) :=
  a ≠ b ∧ (∀ y ∈ fiber k, y ≠ a.val → y ≠ b.val → ¬ X.Active k y) ∧
    (Detectable X k a.val ∨ Detectable X k b.val)

theorem TwoSites.reverse (hs : TwoSites X k a b) : TwoSites X k b a :=
  ⟨hs.1.symm,fun y hy hn ha => hs.2.1 y hy ha hn,hs.2.2.symm⟩

theorem TwoSites.parity (hs : TwoSites X k a b)
    (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hz : Outer.Bundled (encoding h hw) P l) (hp : GateAt X P k) :
    PairState (C:=C) k d w v l a b := by
  rcases hs.2.2 with ha|hb
  · exact pair_state h hw ho hz hs.1 hs.2.1 (ha.signal a.property hp)
  exact reverse_state (pair_state h hw ho hz hs.1.symm hs.reverse.2.1 (hb.signal b.property hp))

theorem tagged (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (lp : LocalPlan h hw r P) (hl : Leaves d C w r k) : GateAt X P k :=
  lp.1 k ((terminal_iff h hw (down hm.1 hm.2.1 k)).mp hl).1

theorem exit_rate (hp : GateAt X P k) :
    toll X P v k = 2 * (Physical.charge X v k : ℝ) := by
  unfold toll Physical.charge
  rw [hp.held]
  split <;> simp [mul_add]

theorem pair_limit {m : ℕ} (hp : GateAt X P k) (hv : C.owner v = r)
    (hd : demand X r k ≤ C.allowance k + m) :
    4 * ((fiber k).card : ℝ) - 2 * (m : ℝ) + toll X P v k ≤ limit r k := by
  rw [exit_rate hp,limit]
  rw [demand_eq hv] at hd
  have hn := Nat.cast_le (α:=ℝ) |>.mpr hd
  by_cases he : k = r <;> simp only [he,ite_true,ite_false,
    Nat.cast_add,Nat.cast_zero,Nat.cast_ofNat,Wiring.base] at hn ⊢ <;> linarith

end Poly.Layout.Physical
