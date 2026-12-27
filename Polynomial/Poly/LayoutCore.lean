import Poly.LayoutReach

/-! # Computing the packing, non-bridge edges and bridge components -/
namespace Poly.Layout
open Trim Gap Gap.Contraction GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def packing (d : Record) : Rows :=
  let r := List.range d.1.1.1.1.length
  r.map fun i => r.filter fun j =>
    (row d.2.2.1 i).contains j || (row d.1.1.1.2 i).contains j

def omitEdge (A : Rows) (x y : ℕ) : Rows :=
  let r := List.range A.length
  r.map fun i => r.filter fun j =>
    (row A i).contains j && !(i == x && j == y) && !(i == y && j == x)

def unbridged (A : Rows) : Rows :=
  let r := List.range A.length
  r.map fun i => r.filter fun j => (row A i).contains j && (reach (omitEdge A i j) i).contains j

def interior (d : Record) := unbridged (packing d)

def fibers (d : Record) : Rows :=
  let A := interior d
  (List.range A.length).map fun i => (List.range A.length).filter fun j =>
    (reach A i).contains j

theorem packing_time : ComputableInPolyTime packing ERecord ER := by
  unfold packing ERecord EO EI EP EInfo ER EL
  dsimp only
  fun_prop

variable {α : Type} {e : α ↪ List Bool}
@[fun_prop] theorem omitEdge_time {A : α → Rows} {x y : α → ℕ}
    (ha : ComputableInPolyTime A e ER) (hx : ComputableInPolyTime x e encUnary)
    (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun a => omitEdge (A a) (x a) (y a)) e ER := by
  unfold omitEdge ER EL
  dsimp only
  fun_prop

theorem unbridged_time : ComputableInPolyTime unbridged ER ER := by
  unfold unbridged ER EL
  dsimp only
  fun_prop

theorem interior_time : ComputableInPolyTime interior ERecord ER :=
  unbridged_time.comp packing_time

theorem fibers_time : ComputableInPolyTime fibers ERecord ER := by
  have h : ComputableInPolyTime (fun A : Rows =>
      (List.range A.length).map fun i =>
        (List.range A.length).filter fun j => (reach A i).contains j) ER ER := by
    unfold ER EL
    fun_prop
  exact h.comp interior_time

variable {n : ℕ} {G M : SimpleGraph (Fin n)} {C : Cover G} {d : Record} {A : Rows}

theorem packing_codes (h : Recorded d C) : Codes (packing d) C.packing := by
  unfold packing
  dsimp only
  rw [h.1.1.1]
  refine ⟨by simp,?_⟩
  intro i j
  change j.val ∈ _ ↔ j ∈ Slots.kept C.m i ∨ C.F.Adj i j
  rw [← h.2.2.1,mem_marks,← h.1.2.1.2]
  simp [row_range]

theorem omit_codes (ha : Codes A M) (x y : Fin n) :
    Codes (omitEdge A x.val y.val) (Lines.breakAt M x y) := by
  unfold omitEdge
  dsimp only
  rw [ha.1]
  refine ⟨by simp,?_⟩
  intro i j
  simp [row_range,ha.2,Lines.breakAt,← Fin.ext_iff,and_assoc]
  tauto

theorem nonbridge (i j : Fin n) (h : M.Adj i j) :
    (Lines.breakAt M i j).Reachable i j ↔ part M i = part M j := by
  let B := Lines.breakAt M i j
  constructor
  · intro hr
    by_contra hn
    obtain ⟨s,hs,hi,hj⟩ := Contraction.bridge h hn
    have aux {v : Fin n} (hv : B.Reachable i v) : s v := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at hv
      induction hv with
      | refl => exact hi
      | tail _ he ih => exact by_contra fun hx => he.2.1 (hs he.1 ih hx h hi hj)
    exact hj (aux hr)
  intro hpart
  by_contra hn
  let s := B.Reachable i
  have sameEnds {a b : Fin n} (hab : M.Adj a b) (ha : s a) (hb : ¬s b) :
      a = i ∧ b = j := by
    by_contra hne
    have hne' : ¬(a = j ∧ b = i) := by
      rintro ⟨rfl,rfl⟩
      exact hn ha
    exact hb (ha.trans (show B.Adj a b from ⟨hab,hne,hne'⟩).reachable)
  have hs : Thin M s := by
    intro a b c d hab ha hb hcd hc hd
    have hx := sameEnds hab ha hb
    have hy := sameEnds hcd hc hd
    exact ⟨hx.1.trans hy.1.symm,hx.2.trans hy.2.symm⟩
  exact hn ((hs.constant hpart).mp SimpleGraph.Reachable.rfl)

theorem interior_codes (h : Recorded d C) :
    Codes (interior d) (Contraction.core C.packing) := by
  have ha := packing_codes h
  unfold interior unbridged
  dsimp only
  rw [ha.1]
  refine ⟨by simp,?_⟩
  intro i j
  simp only [row_range,List.mem_filter,List.mem_range,Fin.isLt,true_and,Bool.and_eq_true,
    List.contains_iff_mem,ha.2,reach_iff (omit_codes ha i j),internal]
  exact and_congr_right fun he => nonbridge i j he

theorem fiber_eq (h : Recorded d C) (i : Fin n) :
    row (fibers d) i.val = (List.range n).filter fun j =>
      (reach (interior d) i.val).contains j := by
  unfold fibers
  dsimp only
  rw [(interior_codes h).1,row_range]

theorem fiber_mem (h : Recorded d C) (i j : Fin n) :
    j.val ∈ row (fibers d) i.val ↔ C.owner i = C.owner j := by
  rw [fiber_eq h]
  simp only [List.mem_filter,List.mem_range,Fin.isLt,true_and,List.contains_iff_mem,
    reach_iff (interior_codes h),Cover.owner,same]

theorem fiber_codes (h : Recorded d C) (i : Fin n) :
    marks n (fibers d) i = fiber (C.owner i) := by
  ext j
  rw [mem_marks,fiber_mem h,mem_fiber,eq_comm]
  rfl

end Poly.Layout
