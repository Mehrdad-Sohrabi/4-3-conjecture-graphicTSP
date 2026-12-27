import Poly.RedRunWeakRows
import Poly.RedTwinMachine

/-! # Extending the station with a two-terminal solver for blocked cubic pairs -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Trim Poly.Layout Poly.PrismCost Poly.Weave Poly.Layout.Dispatch
open Poly.Unlock Poly.Unlock.Basic Poly.Unlock.Seam
open Finset Gap Gap.Adaptive Gap.Slots Gap.Shore Gap.Source Gap.Lines
open scoped Classical

def redWideExtra (p : Layout.Input) (w : Solution) (i : ℕ) : Rows :=
  Weave.groupBy RedTwin.run p w i

def redWideStation (p : Layout.Input) (w : Solution) (i : ℕ) : Station :=
  let u := redWeakStation p w i
  (u.1,u.2.1,u.2.2 ++ redWideExtra p w i)

set_option maxHeartbeats 1500000 in
theorem redWideExtra_time : ComputableInPolyTime (fun a : Desk => redWideExtra a.1.1 a.1.2 a.2)
    EDesk ER := by
  unfold redWideExtra Weave.groupBy
  exact group_time (f:=fun z => prepBy RedTwin.run z.1.1.1 z.1.1.2 z.1.2 z.2)
    (prep_time (f:=RedTwin.run) RedTwin.run_time)

theorem redWideStation_time : ComputableInPolyTime (fun a : Desk => redWideStation a.1.1 a.1.2 a.2)
    EDesk Weave.ES := by
  unfold redWideStation
  dsimp only
  exact redWeakStation_time.fst'.prod (redWeakStation_time.snd'.fst'.prod
    (listAppend' redWeakStation_time.snd'.snd' redWideExtra_time))


def RedSupplied {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p q : V) :=
  ∀ {n : ℕ} (f : Fin n ≃ V) {A : Rows}, Codes A (G.comap f) →
    Unlock.Table f G p q (RedTwin.run (A,coords f p,coords f q))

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

theorem red_wide_answer (hA : Codes A M) (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val)
    (h : RedSupplied (Blocks.part M S) s t) :
    Table (numbering z) (Blocks.part M S) s t (RedTwin.run (question (A,u))) := by
  have hz : Codes A (M.comap (Equiv.refl (Fin n))) := hA
  have hc := (locate_station z).codes hz
  have he : pos u.1.1.verts (u.1.2.1,u.1.2.2.1) =
      (coords (numbering z) s,coords (numbering z) t) := by
    rw [hs,ht];exact pos_eq (locate_station z) s t
  simp only [question,he]
  exact h (numbering z) hc

variable {I : Type} [Fintype I] {weight : I → ℝ} {r : I → Common}

theorem red_wide_earns (hz : ∀ i, Permitted G S base level (r i) u)
    (hf : Full z M) (hA : Codes A M) (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val)
    (hne : s ≠ t) (h : RedSupplied (Blocks.part M S) s t)
    (hw : ∑ i, weight i = 1) (state : I → Bool)
    (hm : (∑ i, if state i then weight i else 0) = 2 / 3)
    (hp : ∀ i, ∀ v ∈ S, Even (twoNeed u (state i) v.val + exitsAt (r i).2.2 v.val))
    {b : ℝ} (he : ∑ i, weight i * (3 * ((pay (r i) u).length : ℝ)) ≤ b) :
    Earns G S base level r weight (enrichBy RedTwin.run (A,u)) (4 * (S.card : ℝ) - 6 + b) := by
  let B := RedTwin.run (question (A,u))
  have hb := red_wide_answer z hA hs ht h
  refine ⟨fun i => 3 * (charge z B (state i) + (pay (r i) u).length),
    fun i => eligible z (hz i) hf hs ht hne hb (state i) (hp i),?_⟩
  simp only [mul_add,sum_add_distrib]
  exact add_le_add (price z hb hw state hm) he

end Poly.Unlock.Register
