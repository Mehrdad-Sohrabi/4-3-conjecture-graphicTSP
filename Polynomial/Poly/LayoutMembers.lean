import Poly.LayoutCore

/-! # Canonical names for the members

A vertex names the first vertex in its bridge component. Filtering for
fixed points produces one representative for each component, without
quotient data in the machine.
-/
namespace Poly.Layout
open Trim Gap Gap.Contraction GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def order (d : Record) := d.1.1.1.1.length
def leader (d : Record) (i : ℕ) := (row (fibers d) i).headD 0
def pieces (d : Record) := (List.range (order d)).filter fun i => leader d i == i

theorem order_time : ComputableInPolyTime order ERecord encUnary := by
  unfold order ERecord EO EI EP EInfo ER EL
  polytime

variable {α : Type} {e : α ↪ List Bool} {a : α → Record} {i : α → ℕ}

@[fun_prop] theorem fibers' (ha : ComputableInPolyTime a e ERecord) :
    ComputableInPolyTime (fun x => fibers (a x)) e ER := fibers_time.comp ha

@[fun_prop] theorem order' (ha : ComputableInPolyTime a e ERecord) :
    ComputableInPolyTime (fun x => order (a x)) e encUnary := order_time.comp ha

@[fun_prop] theorem leader_time (ha : ComputableInPolyTime a e ERecord)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => leader (a x) (i x)) e encUnary :=
  listHeadDWithInput (row_time (fibers' ha) hi) (const 0)

@[fun_prop] theorem pieces_time (ha : ComputableInPolyTime a e ERecord) :
    ComputableInPolyTime (fun x => pieces (a x)) e EL := by
  unfold pieces EL
  fun_prop

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

theorem order_eq (h : Recorded d C) : order d = n := h.1.1.1

theorem list_fiber (h : Recorded d C) (i : Fin n) : Valid n (row (fibers d) i.val) := by
  rw [fiber_eq h]
  exact (valid_range _).sub List.filter_sublist

theorem owns (h : Recorded d C) (i : Fin n) :
    ∃ v : Fin n, v.val = leader d i.val ∧ C.owner i = C.owner v := by
  have hm : leader d i.val ∈ row (fibers d) i.val := by
    have hi := (fiber_mem h i i).mpr rfl
    unfold leader
    cases he : row (fibers d) i.val with
    | nil => simp [he] at hi
    | cons => simp
  let v : Fin n := ⟨_,(list_fiber h i).2 _ hm⟩
  exact ⟨v,rfl,(fiber_mem h i v).mp hm⟩

theorem leader_iff (h : Recorded d C) (i j : Fin n) :
    leader d i.val = leader d j.val ↔ C.owner i = C.owner j := by
  constructor
  · intro he
    obtain ⟨u,hu,hi⟩ := owns h i
    obtain ⟨v,hv,hj⟩ := owns h j
    have huv : u = v := Fin.ext (hu.trans (he.trans hv.symm))
    exact hi.trans ((congrArg _ huv).trans hj.symm)
  intro he
  suffices row (fibers d) i.val = row (fibers d) j.val by simp [leader,this]
  rw [fiber_eq h,fiber_eq h]
  apply List.filter_congr
  intro a ha
  let v : Fin n := ⟨a,List.mem_range.mp ha⟩
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  change v.val ∈ reach _ _ ↔ v.val ∈ reach _ _
  rw [reach_iff (interior_codes h),reach_iff (interior_codes h),← same,← same]
  exact iff_of_eq (congrArg (fun k => k = C.owner v) he)

noncomputable def name (d : Record) (C : Cover G) (k : C.Piece) :=
  leader d (onto C.packing k).choose.val

theorem name_owner (h : Recorded d C) (i : Fin n) : name d C (C.owner i) = leader d i.val :=
  (leader_iff h _ _).mpr (onto C.packing (C.owner i)).choose_spec

theorem name_inj (h : Recorded d C) : Function.Injective (name d C) := by
  intro k l
  obtain ⟨i,rfl⟩ := onto C.packing k
  obtain ⟨j,rfl⟩ := onto C.packing l
  change name d C (C.owner i) = name d C (C.owner j) → C.owner i = C.owner j
  rw [name_owner h,name_owner h,leader_iff h]
  exact id

theorem name_mem (h : Recorded d C) (k : C.Piece) : name d C k ∈ pieces d := by
  obtain ⟨i,rfl⟩ := onto C.packing k
  change name d C (C.owner i) ∈ _
  obtain ⟨v,hv,he⟩ := owns h i
  rw [name_owner h,← hv,pieces,List.mem_filter,order_eq h]
  exact ⟨List.mem_range.mpr v.isLt,beq_iff_eq.mpr (((leader_iff h i v).mpr he).symm.trans hv.symm)⟩

theorem mem_pieces (h : Recorded d C) {a : ℕ} :
    a ∈ pieces d ↔ ∃ k, name d C k = a := by
  refine ⟨?_,by rintro ⟨k,rfl⟩;exact name_mem h k⟩
  rw [pieces,List.mem_filter,order_eq h,List.mem_range,beq_iff_eq]
  rintro ⟨ha,he⟩
  let i : Fin n := ⟨a,ha⟩
  exact ⟨C.owner i,(name_owner h i).trans he⟩

theorem name_vertex (h : Recorded d C) (k : C.Piece) :
    ∃ v : Fin n, v.val = name d C k ∧ C.owner v = k := by
  obtain ⟨i,rfl⟩ := onto C.packing k
  obtain ⟨v,hv,he⟩ := owns h i
  exact ⟨v,hv.trans (name_owner h i).symm,he.symm⟩

theorem mem_cell (h : Recorded d C) (k : C.Piece) (i : Fin n) :
    i.val ∈ row (fibers d) (name d C k) ↔ C.owner i = k := by
  obtain ⟨v,hv,he⟩ := name_vertex h k
  rw [← hv,fiber_mem h,he,eq_comm]

theorem cell (h : Recorded d C) (k : C.Piece) :
    Valid n (row (fibers d) (name d C k)) ∧
    elems n (row (fibers d) (name d C k)) = fiber k := by
  obtain ⟨v,hv,he⟩ := name_vertex h k
  rw [← hv,← he]
  exact ⟨list_fiber h _,fiber_codes h _⟩

theorem pieces_valid (h : Recorded d C) : Valid n (pieces d) := by
  rw [pieces,order_eq h]
  exact (valid_range _).sub List.filter_sublist

noncomputable def indexing (h : Recorded d C) :
    C.Piece ≃ {i // i ∈ pieces d} :=
  Equiv.ofBijective (fun k => ⟨name d C k,name_mem h k⟩)
    ⟨fun _ _ he => name_inj h (congrArg Subtype.val he),by
      rintro ⟨i,hi⟩
      obtain ⟨k,hk⟩ := (mem_pieces h).mp hi
      exact ⟨k,Subtype.ext hk⟩⟩

end Poly.Layout
