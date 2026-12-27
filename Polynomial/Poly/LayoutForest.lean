import Poly.LayoutMembers

/-! # Quotient adjacency and the prescribed forest

The list at a representative stores representative names. For a
prescribed link `site` reads off its unique physical endpoint on the
first side. This recovers the endpoint of the proof's chosen rail label.
-/
namespace Poly.Layout
open Trim Gap Gap.Contraction GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def contacts (d : Record) (A : Rows) (x y : ℕ) :=
  (row (fibers d) x).filter fun i =>
    (row (fibers d) y).any fun j => (row A i).contains j

def project (d : Record) (A : Rows) :=
  (List.range (order d)).map fun x =>
    (pieces d).filter fun y => x != y && !(contacts d A x y).isEmpty

def forest (d : Record) := project d (packing d)

def site (d : Record) (x y : ℕ) := (contacts d (packing d) x y).headD 0

variable {α : Type} {e : α ↪ List Bool} {a : α → Record} {x y : α → ℕ}
    {B : α → Rows}

@[fun_prop] theorem packing' (ha : ComputableInPolyTime a e ERecord) :
    ComputableInPolyTime (fun t => packing (a t)) e ER := packing_time.comp ha

@[fun_prop] theorem contacts_time (ha : ComputableInPolyTime a e ERecord)
    (hb : ComputableInPolyTime B e ER) (hx : ComputableInPolyTime x e encUnary)
    (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun t => contacts (a t) (B t) (x t) (y t)) e EL := by
  unfold contacts EL
  fun_prop

@[fun_prop] theorem project_time (ha : ComputableInPolyTime a e ERecord)
    (hb : ComputableInPolyTime B e ER) :
    ComputableInPolyTime (fun t => project (a t) (B t)) e ER := by
  unfold project ER EL
  fun_prop

theorem forest_time : ComputableInPolyTime forest ERecord ER := project_time id' packing_time

@[fun_prop] theorem site_time (ha : ComputableInPolyTime a e ERecord)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun t => site (a t) (x t) (y t)) e encUnary :=
  listHeadDWithInput (contacts_time ha (packing' ha) hx hy) (const 0)

variable {n : ℕ} {G M : SimpleGraph (Fin n)} {C : Cover G} {d : Record} {A : Rows}

theorem contacts_mem (h : Recorded d C) (ha : Codes A M) (k l : C.Piece) (v : ℕ) :
    v ∈ contacts d A (name d C k) (name d C l) ↔
      ∃ i j : Fin n, i.val = v ∧ C.owner i = k ∧ C.owner j = l ∧ M.Adj i j := by
  rw [contacts,List.mem_filter,List.any_eq_true]
  constructor
  · rintro ⟨hi,j,hj,he⟩
    let a : Fin n := ⟨v,(cell h k).1.2 _ hi⟩
    let b : Fin n := ⟨j,(cell h l).1.2 _ hj⟩
    exact ⟨a,b,rfl,(mem_cell h k a).mp hi,(mem_cell h l b).mp hj,
      (ha.2 a b).mp (List.contains_iff_mem.mp he)⟩
  rintro ⟨i,j,rfl,hi,hj,he⟩
  exact ⟨(mem_cell h k i).mpr hi,j.val,(mem_cell h l j).mpr hj,
    List.contains_iff_mem.mpr ((ha.2 i j).mpr he)⟩

theorem project_row (h : Recorded d C) (k : C.Piece) (A : Rows) :
    row (project d A) (name d C k) =
      (pieces d).filter (fun y => name d C k != y && !(contacts d A (name d C k) y).isEmpty) := by
  obtain ⟨i,hi,_⟩ := name_vertex h k
  rw [project,order_eq h,← hi,row_range]

theorem populated {α : Type} (s : List α) : (!s.isEmpty) = true ↔ ∃ a, a ∈ s := by
  cases s <;> simp

theorem project_mem (h : Recorded d C) (ha : Codes A M) (k l : C.Piece) :
    name d C l ∈ row (project d A) (name d C k) ↔ (graph C.packing M).Adj k l := by
  rw [project_row h,List.mem_filter]
  simp only [name_mem h l,true_and,Bool.and_eq_true,bne_iff_ne,(name_inj h).ne_iff,
    populated]
  simp only [contacts_mem h ha]
  constructor
  · rintro ⟨hne,v,i,j,_,hi,hj,he⟩
    exact ⟨hne,i,j,hi,hj,he⟩
  rintro ⟨hne,i,j,hi,hj,he⟩
  exact ⟨hne,_,i,j,rfl,hi,hj,he⟩

theorem forest_mem (h : Recorded d C) (k l : C.Piece) :
    name d C l ∈ row (forest d) (name d C k) ↔ (prescribed C.packing).Adj k l :=
  project_mem h (packing_codes h) k l

theorem site_of_link (h : Recorded d C) {i j : Fin n} (he : C.packing.Adj i j)
    (hn : C.owner i ≠ C.owner j) :
    site d (name d C (C.owner i)) (name d C (C.owner j)) = i.val := by
  have hm := contacts_mem h (packing_codes h) (C.owner i) (C.owner j)
  let s := contacts d (packing d) (name d C (C.owner i)) (name d C (C.owner j))
  have hs : s.headD 0 ∈ s := by
    have hi : i.val ∈ s := (hm _).mpr ⟨i,j,rfl,rfl,rfl,he⟩
    cases hs : s with
    | nil => simp [hs] at hi
    | cons => simp
  obtain ⟨a,b,ha,h1,h2,h3⟩ := (hm _).mp hs
  exact ha.symm.trans (congrArg Fin.val (Contraction.unique he hn h3 h1 h2).1.symm)

theorem site_of_rail (h : Recorded d C) {k l : C.Piece}
    (he : (prescribed C.packing).Adj k l) {z} (hz : C.rail.label k l = some z) :
    site d (name d C k) (name d C l) = (C.contact k z).val := by
  obtain ⟨hn,i,j,rfl,rfl,hij⟩ := he
  exact (site_of_link h hij hn).trans (congrArg Fin.val (C.rail_contact hij hn hz)).symm

end Poly.Layout
