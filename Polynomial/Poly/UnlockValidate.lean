import Poly.UnlockTest
namespace Poly.Unlock
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Trim Poly.Layout Poly.PrismCost

variable {α : Type} {e : α ↪ List Bool} {n : α → ℕ} {a b : α → Rows} {p : α → Route}
@[fun_prop] theorem positive_time (hn : ComputableInPolyTime n e encUnary)
    (hb : ComputableInPolyTime b e ER) :
    ComputableInPolyTime (fun x => positive (n x) (b x)) e ER := by
  unfold positive matrixEntry ER EL
  polytime

@[fun_prop] theorem connected_time (hn : ComputableInPolyTime n e encUnary)
    (hb : ComputableInPolyTime b e ER) :
    ComputableInPolyTime (fun x => connected (n x) (b x)) e encBool := by
  unfold connected
  fun_prop

@[fun_prop] theorem check_time (ha : ComputableInPolyTime a e ER)
    (hb : ComputableInPolyTime b e ER) :
    ComputableInPolyTime (fun x => check (a x) (b x)) e encBool := by
  unfold check matrixEntry
  fun_prop

@[fun_prop] theorem mass_time {i : α → ℕ} (hn : ComputableInPolyTime n e encUnary)
    (hb : ComputableInPolyTime b e ER) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => mass (n x) (b x) (i x)) e encUnary := by
  unfold mass matrixEntry;polytime

@[fun_prop] theorem total_time (hn : ComputableInPolyTime n e encUnary)
    (hb : ComputableInPolyTime b e ER) :
    ComputableInPolyTime (fun x => total (n x) (b x)) e encUnary := by
  unfold total;polytime

@[fun_prop] theorem even_time (hn : ComputableInPolyTime n e encUnary)
    (hb : ComputableInPolyTime b e ER) :
    ComputableInPolyTime (fun x => evenB (n x) (b x)) e encBool := by
  unfold evenB;polytime

@[fun_prop] theorem odd_time (hp : ComputableInPolyTime p e ERoute)
    (hb : ComputableInPolyTime b e ER) :
    ComputableInPolyTime (fun x => oddB (p x) (b x)) e encBool := by
  unfold oddB;polytime

theorem test_time : ComputableInPolyTime (fun p : Route × Trim.Pair => test p.1 p.2)
    (encPair ERoute EP) encBool := by
  unfold test ERoute ER EL EP encE
  dsimp only
  polytime

def choose (z : Route × List Trim.Pair) : Trim.Pair :=
  (z.2.filter (test z.1)).headD ([],[])

theorem choose_time : ComputableInPolyTime choose (encPair ERoute (encList EP)) EP := by
  have h := filterWithInput (test:=fun z : Route × List Trim.Pair => test z.1)
    (snd ERoute (encList EP)) (test_time.comp ((fst (encPair ERoute (encList EP)) EP).fst'.prod
      (snd _ _)))
  exact listHeadDWithInput h (const ([],[]))

theorem choose_spec {n : ℕ} {G : SimpleGraph (Fin n)} {A : Rows} {p q : Fin n}
    {l : List Trim.Pair} (ha : Codes A G) (h : ∃ z ∈ l, Good G p q z) :
    Good G p q (choose ((A,p.val,q.val),l)) := by
  obtain ⟨z,hz,ht⟩ := h
  have hz' := List.mem_filter.mpr ⟨hz,(test_iff ha).mpr ht⟩
  have hmem : choose ((A,p.val,q.val),l) ∈ l.filter (test (A,p.val,q.val)) := by
    unfold choose
    dsimp only
    cases he : l.filter (test (A,p.val,q.val)) with
    | nil => exact (List.ne_nil_of_mem hz' he).elim
    | cons => exact List.mem_cons_self
  exact (test_iff ha).mp (List.mem_filter.mp hmem).2

end Poly.Unlock
