import Poly.RedRunSingleNames

/-! # A single strict saving at a weak pair -/
namespace Poly.Unlock.RedSingle
open Poly.Unlock.Patches Poly.Unlock.Basic
open GraphicTSP Poly.Trim Poly.Block Poly.Unlock.Seam
open Finset Gap Gap.Blocks Gap.Replacement
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {n : ℕ} {f : Fin n ≃ V} {A : Rows} {u v : ↥S} {a b : ↥T}

variable {L K : List ℕ} {B D : Trim.Pair} {I : Type} [Fintype I]
    (s : Ticket f G A S u v L B)

/-- Only the exterior has to be supplied. Internal edge costs, internal
cuts and the choice of the actual matrices are handled by the solver. -/
structure Schedule (f : Fin n ≃ V) (G : SimpleGraph V) (x y : V)
    (u v : ↥S) (pool : List Rows) (w : I → ℝ)
    (M : I → Rows) (p d : I → Bool) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  unit : (∑ i, w i) = 1
  left : Earning w p
  target : Earning w d
  printed : ∀ i, M i ∈ pool
  sound : ∀ i, Exterior G S ∅ (back f (M i))
  parity : ∀ i z, Odd (deg (back f (M i)) z + charge u v (p i) z) ↔
    d i = true ∧ (z = x ∨ z = y)
  price : (∑ i, w i * (3 * Gap.length (back f (M i)))) ≤
    4 * ((Fintype.card V : ℝ) - S.card) + 2

variable {x y : V} {pool : List Rows} {w : I → ℝ} {M : I → Rows} {p d : I → Bool}
include s

theorem cost (hA : Codes A (G.comap f)) (h : Schedule f G x y u v pool w M p d) :
    (∑ i, w i * (3 * Gap.length (back f (row A (M i) L B (p i))))) + 4 ≤
      4 * (Fintype.card V : ℝ) := by
  simp only [RedSingle.read s hA, size, mul_add, sum_add_distrib]
  have he : Gap.length (back (vacant f).chart []) = 0 := by simp [Gap.length]
  simp only [he,mul_zero,sum_const_zero,add_zero]
  linarith only [s.price h.unit p h.left,h.price]

theorem select_pair (hA : Codes A (G.comap f))
    (h : Schedule f G x y u v pool w M p d) :
    ∃ c o : I, WeakTable f G x y
      (row A (M c) L B (p c), row A (M o) L B (p o)) := by
  let out (i : I) := row A (M i) L B (p i)
  obtain ⟨c,o,hc,ho,hl⟩ := Terminal.best_states w d (fun i => Gap.length (back f (out i)))
    h.nonneg h.unit h.target
  have H (i : I) : Physical G (back f (out i)) ∧ ∀ z, Odd (deg (back f (out i)) z) ↔
      d i = true ∧ (z = x ∨ z = y) := by
    obtain ⟨h₁,h₂⟩ := RedSingle.route s hA (M i) (p i) (h.sound i)
    exact ⟨h₁,fun z => (h₂ z).trans (h.parity i z)⟩
  obtain ⟨rc,pc⟩ := H c
  obtain ⟨ro,po⟩ := H o
  refine ⟨c,o,⟨rc.symm,rc.supp,?_,rc.conn⟩,⟨ro.symm,ro.supp,?_,ro.conn⟩,?_⟩
  · intro z
    apply Nat.not_odd_iff_even.mp
    exact fun hz => Bool.false_ne_true (hc.symm.trans ((pc z).mp hz).1)
  · intro z
    simpa only [ho,true_and] using po z
  exact (add_le_add_left hl 4).trans (cost s hA h)

theorem ready (hA : Codes A (G.comap f))
    (h : Schedule f G x y u v pool w M p d) :
    WeakTable f G x y (RedSingle.solve ((A,coords f x,coords f y),pool)) := by
  obtain ⟨c,o,ht⟩ := RedSingle.select_pair s hA h
  let r : Patches.Input := ((A,coords f x,coords f y),pool)
  have mem (i : I) : row A (M i) L B (p i) ∈ RedSingle.batch r :=
    List.mem_flatMap.mpr ⟨_,h.printed i,RedSingle.listed s _ _⟩
  apply weak_table_names f
  apply weakSelect_spec hA
  exact ⟨_,List.mem_flatMap.mpr
    ⟨_,mem c,List.mem_map.mpr ⟨_,mem o,rfl⟩⟩,RedSingle.table_good ht⟩

theorem printed {m : Rows} (hm : m ∈ RedTwin.initial (A,coords f x,coords f y)) :
    Patches.erase A.length m L [] ∈ RedSingle.menus (A,coords f x,coords f y) := by
  apply List.mem_flatMap.mpr
  refine ⟨m,hm,?_⟩
  exact List.mem_map.mpr ⟨((L,select B true),([],[])),
    List.mem_map.mpr ⟨_,s.listed true,rfl⟩,rfl⟩

end Poly.Unlock.RedSingle
