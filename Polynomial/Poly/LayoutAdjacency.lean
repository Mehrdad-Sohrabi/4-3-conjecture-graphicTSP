import Poly.LayoutSplit

/-! # Reading the underlying split graph from the table -/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def joined (r : Table) (x y : ℕ) :=
  x != y && r.any fun z => z.2 == (x,y) || z.2 == (y,x)

def rows (n : ℕ) (r : Table) :=
  let a := List.range n
  a.map fun x => a.filter (joined r x)

variable {α : Type} {e : α ↪ List Bool}
    {a : α → ℕ} {r : α → Table} {x y : α → ℕ}

@[fun_prop] theorem joined_time (hr : ComputableInPolyTime r e ET)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun t => joined (r t) (x t) (y t)) e encBool := by
  unfold joined
  fun_prop

@[fun_prop] theorem rows_time (ha : ComputableInPolyTime a e encUnary)
    (hr : ComputableInPolyTime r e ET) :
    ComputableInPolyTime (fun t => rows (a t) (r t)) e ER := by
  unfold rows ER EL
  dsimp only
  fun_prop

theorem row_joined {x y n : ℕ} (hx : x < n) (hy : y < n) (r : Table) :
    y ∈ row (rows n r) x ↔ joined r x y := by
  let u : Fin n := ⟨x,hx⟩
  unfold rows
  dsimp only
  rw [row_range _ u,List.mem_filter,and_iff_right (List.mem_range.mpr hy)]

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ}

theorem join_test (h : Recorded d C) (x y : Points d C t) :
    joined (network (graphInput G,d) s t) (point d C t x) (point d C t y) ↔
      (Separation.graph (split d C s t)).Adj x y := by
  let L := split d C s t
  let J := point d C t
  have hi := point_inj h t
  simp only [joined,Bool.and_eq_true,bne_iff_ne,hi.ne_iff,List.any_eq_true,
    Bool.or_eq_true,beq_iff_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨z,hz,ht⟩
    obtain ⟨u,rfl⟩ := (network_mem h).mp hz
    refine ⟨u,?_⟩
    rcases endpoints h u with he|he <;> rw [he] at ht <;>
      simp only [Prod.mk.injEq,hi.eq_iff] at ht
    · exact ht
    exact ht.elim (fun hh => .inr hh.symm) (fun hh => .inl hh.symm)
  rintro ⟨u,hu⟩
  refine ⟨_,(network_mem h).mpr ⟨u,rfl⟩,?_⟩
  rcases endpoints h u with he|he <;> rw [he] <;>
    simp only [Prod.mk.injEq,hi.eq_iff]
  · exact hu
  exact hu.elim (fun hh => .inr hh.symm) (fun hh => .inl hh.symm)

theorem point_lt (h : Recorded d C) (ht : t ⊆ pieces d) (x : Points d C t) :
    point d C t x < order d + 2 := by
  rw [order_eq h]
  rcases x with (_|_|i)
  · simp [point]
  · simp [point]
  exact Nat.add_lt_add_right ((pieces_valid h).2 _ (ht (in_decode.mp i.property))) 2

theorem split_read (h : Recorded d C) (ht : t ⊆ pieces d) (s : List ℕ) :
    Read (point d C t) (nodes t) (rows (order d + 2) (network (graphInput G,d) s t))
      (Separation.graph (split d C s t)) :=
  ⟨point_inj h t,point_names h ht,fun x y =>
    (row_joined (point_lt h ht x) (point_lt h ht y) _).trans (join_test h _ _)⟩

end Poly.Layout
