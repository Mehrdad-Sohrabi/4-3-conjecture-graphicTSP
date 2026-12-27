import Poly.QuietSheetSpec
import Poly.UnlockValidate

/-! Polynomial verification of both terminal matrices in a physical sheet. -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Trim Poly.Unlock Poly.Unlock.Seam Poly.Block
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {Z : Finset (Fin n)} {x y : ↥Z} {s : Sheet}

def shoreNames (n : ℕ) (U : List ℕ) := (List.range n).filter U.contains

def shoreMatrix (L : List ℕ) (B : Rows) := L.map fun i => L.map (matrixEntry B i)

def shoreOutside (n : ℕ) (L : List ℕ) (B : Rows) :=
  (List.range n).all fun i => (List.range n).all fun j =>
    (L.contains i && L.contains j) || matrixEntry B i j == 0

def checkedMatrix (d : Record) (s : Sheet) (x y : ℕ) :=
  let L := shoreNames (order d) s.1.1
  (shoreOutside (order d) s.1.1 s.2.1 && shoreOutside (order d) s.1.1 s.2.2) &&
    Unlock.test (Seam.induced (packing d) L,L.idxOf x,L.idxOf y)
      (shoreMatrix L s.2.1,shoreMatrix L s.2.2)

section
variable {α : Type} {e : α ↪ List Bool} {a b : α → ℕ} {d' : α → Record} {s' : α → Sheet}
  {N : α → ℕ} {L : α → List ℕ} {B : α → Rows}

@[fun_prop] theorem shoreNames_time (hn : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime L e EL) :
    ComputableInPolyTime (fun t => shoreNames (N t) (L t)) e EL := by
  unfold shoreNames
  fun_prop

@[fun_prop] theorem shoreMatrix_time (hl : ComputableInPolyTime L e EL)
    (hb : ComputableInPolyTime B e ER) :
    ComputableInPolyTime (fun t => shoreMatrix (L t) (B t)) e ER := by
  unfold shoreMatrix matrixEntry
  fun_prop

@[fun_prop] theorem shoreOutside_time (hn : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime L e EL) (hb : ComputableInPolyTime B e ER) :
    ComputableInPolyTime (fun t => shoreOutside (N t) (L t) (B t)) e encBool := by
  unfold shoreOutside matrixEntry
  fun_prop

@[fun_prop] theorem checkedMatrix_time (hd : ComputableInPolyTime d' e ERecord)
    (hs : ComputableInPolyTime s' e ESheet) (hx : ComputableInPolyTime a e encUnary)
    (hy : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun t => checkedMatrix (d' t) (s' t) (a t) (b t)) e encBool := by
  have hn := order_time.comp hd
  have hl := shoreNames_time hn hs.fst'.fst'
  have ha := Seam.induced_time.comp ((packing_time.comp hd).prod hl)
  have hc := shoreMatrix_time hl hs.snd'.fst'
  have ho := shoreMatrix_time hl hs.snd'.snd'
  have hh : ComputableInPolyTime (fun t =>
    let l := shoreNames (order (d' t)) (s' t).1.1
    (l.idxOf (a t),l.idxOf (b t))) e PrismCost.encE := by
    unfold PrismCost.encE
    dsimp only
    simp only [Function.comp_def] at hl
    fun_prop
  have hh' := bool_and'
    (bool_and' (shoreOutside_time hn hs.fst'.fst' hs.snd'.fst')
      (shoreOutside_time hn hs.fst'.fst' hs.snd'.snd'))
    (Unlock.test_time.comp ((ha.prod hh).prod (hc.prod ho)))
  simp only [Function.comp_def] at hh'
  exact hh'

end

theorem shoreOutside_iff {L : List ℕ} {B : Rows} (hl : ∀ v : Fin n, v.val ∈ L ↔ v ∈ Z) :
    shoreOutside n L B = true ↔
      ∀ u v : Fin n, ¬ (u ∈ Z ∧ v ∈ Z) → tourMatrix n B u v = 0 := by
  simp only [shoreOutside,alln,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    hl,beq_iff_eq,or_iff_not_imp_left,tourMatrix]

theorem shoreLocated (hv : ∀ v : Fin n, v.val ∈ s.1.1 ↔ v ∈ Z) :
    Seam.Located (Equiv.refl (Fin n)) Z (shoreNames n s.1.1) := by
  refine ⟨List.nodup_range.filter _,fun _ h => List.mem_range.mp (List.mem_filter.mp h).1,?_⟩
  intro v
  simp [shoreNames,coords,hv]

end Poly.Layout.Physical.Remote
