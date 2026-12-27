import Poly.RedRunFinalMenu
import Poly.RedRunSingleReady
import Poly.RedRunDual

/-! # The combined terminal menu including the one-shore weak solver -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Trim Poly.Layout Poly.PrismCost Poly.Weave Poly.Layout.Dispatch
open Poly.Unlock Poly.Unlock.Basic Poly.Unlock.Seam
open Finset Gap Gap.Adaptive Gap.Slots Gap.Shore Gap.Source Gap.Lines
open scoped Classical

def redCoreExtra (p : Layout.Input) (w : Solution) (i : ℕ) : Rows :=
  Weave.groupBy RedSingle.run p w i

def redCoreStation (a : Desk) : Station :=
  let u := redFinalStation a
  (u.1,u.2.1,u.2.2 ++ redCoreExtra a.1.1 a.1.2 a.2)

theorem redCoreStation_include (a : Desk) :
    tables (redStation a.1.1 a.1.2 a.2) ⊆ tables (redCoreStation a) :=
  List.Subset.trans (redFinalStation_include a) (tables_append _ _)


theorem redCoreExtra_time : ComputableInPolyTime (fun a : Desk => redCoreExtra a.1.1 a.1.2 a.2)
    EDesk ER := by
  unfold redCoreExtra Weave.groupBy
  exact group_time (f:=fun z => prepBy RedSingle.run z.1.1.1 z.1.1.2 z.1.2 z.2)
    (prep_time (f:=RedSingle.run) RedSingle.run_time)

theorem redCoreStation_time : ComputableInPolyTime redCoreStation
    EDesk Weave.ES := by
  unfold redCoreStation
  dsimp only
  exact redFinalStation_time.fst'.prod (redFinalStation_time.snd'.fst'.prod
    (listAppend' redFinalStation_time.snd'.snd' redCoreExtra_time))


def RedOneSupplied {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p q : V) :=
  ∀ {n : ℕ} (f : Fin n ≃ V) {A : Rows}, Codes A (G.comap f) →
    Unlock.Basic.WeakTable f G p q (RedSingle.run (A,coords f p,coords f q))

end Poly.Layout.Physical

namespace Poly.Unlock.Register
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM
open Poly.Trim Poly.Block Poly.Weave Poly.Coupling.Physical Poly.Unlock.Seam
open Gap Finset
open scoped Classical

variable {n : ℕ} {G M : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Common} {u : Station} {base : Fin n} {level : Fin n → ℕ}
    {s t : ↥S} {A : Rows} (z : Inside G S u.1.1)

open Poly.Layout.Physical

theorem red_core_answer (hA : Codes A M) (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val)
    (h : RedOneSupplied (Blocks.part M S) s t) :
    Basic.WeakTable (numbering z) (Blocks.part M S) s t (RedSingle.run (question (A,u))) := by
  have hz : Codes A (M.comap (Equiv.refl (Fin n))) := hA
  have hc := (locate_station z).codes hz
  have he : pos u.1.1.verts (u.1.2.1,u.1.2.2.1) =
      (coords (numbering z) s,coords (numbering z) t) := by
    rw [hs,ht];exact pos_eq (locate_station z) s t
  simp only [question,he]
  exact h (numbering z) hc

variable {I : Type} [Fintype I] {weight : I → ℝ} {r : I → Common}

theorem red_core_earns (hz : ∀ i, Permitted G S base level (r i) u)
    (hf : Full z M) (hA : Codes A M) (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val)
    (hne : s ≠ t) (h : RedOneSupplied (Blocks.part M S) s t)
    (hw : ∑ i, weight i = 1) (state : I → Bool)
    (hm : (∑ i, if state i then weight i else 0) = 2 / 3)
    (hp : ∀ i, ∀ v ∈ S, Even (twoNeed u (state i) v.val + exitsAt (r i).2.2 v.val))
    {b : ℝ} (he : ∑ i, weight i * (3 * ((pay (r i) u).length : ℝ)) ≤ b) :
    Earns G S base level r weight (enrichBy RedSingle.run (A,u)) (4 * (S.card : ℝ) - 4 + b) := by
  let B := RedSingle.run (question (A,u))
  have hb := red_core_answer z hA hs ht h
  refine ⟨fun i => 3 * (charge z B (state i) + (pay (r i) u).length),
    fun i => eligible_weak z (hz i) hf hs ht hne hb (state i) (hp i),?_⟩
  simp only [mul_add,sum_add_distrib]
  exact add_le_add (price_weak z hb hw state hm) he

end Poly.Unlock.Register
