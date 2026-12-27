import Poly.RemoteRunLaw
import Poly.PruneJointSpec

/-! # The local hypotheses for simultaneous edge deletion -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Gap.Labelled Gap.Circle.Stem Poly.Outer.Pruned
open scoped Classical

def OnlyAt {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E] (P : V → Finset E)
    (a b : E → V) (v : V) : Prop :=
  (P v).Nonempty → P v ⊆ inc a b v ∧ Safe a b v (fun e => decide (e ∈ P v))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {k : C.Piece}
    {v : Fin n} {P : Fin n → Finset X.Wire}

def HitMember (h : Recorded d C) (hw : Written d C X w) (D : List ℕ) (k : C.Piece) :=
  ∃ e, ((encoding h hw).idx e).val ∈ D ∧ C.owner (X.a e) = k

def Bypass (h : Recorded d C) (hw : Written d C X w) (D : List ℕ) :=
  ∀ e, ((encoding h hw).idx e).val ∈ D → ∀ U : Finset (Fin n), (X.a e ∈ U ↔ X.b e ∉ U) →
    ∀ j : X.Wire, ∃ i, ((encoding h hw).idx i).val ∉ D ∧ i ≠ j ∧
      X.a i ∈ fiber (C.owner (X.a e)) ∧ X.b i ∈ fiber (C.owner (X.a e)) ∧ (X.a i ∈ U ↔ X.b i ∉ U)

variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

theorem pruned_bridge (L : ∀ k, Option (X.Pivot k))
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hb : Bypass h hw D) :
    noBridge (fun e : Live (encoding h hw) D => Batch.source L e.val) (fun e => X.b e.val) := by
  intro U e he hf
  obtain ⟨i,hne,hi⟩ := (Batch.valid L).solid U e.val he hf
  by_cases hit : ((encoding h hw).idx i).val ∈ D
  · rw [(Batch.valid L).fixed i (hd i hit)] at hi
    obtain ⟨j,hj,hn,ha,hb',hc⟩ := hb i hit U hi e.val
    refine ⟨⟨j,hj⟩,fun he => hn (congrArg Subtype.val he),?_⟩
    change Batch.source L j ∈ U ↔ X.b j ∉ U
    rwa [(Batch.valid L).fixed j ((mem_fiber.mp ha).trans (mem_fiber.mp hb').symm)]
  exact ⟨⟨i,hit⟩,fun he => hne (congrArg Subtype.val he),hi⟩

end Poly.Layout.Physical.Remote
