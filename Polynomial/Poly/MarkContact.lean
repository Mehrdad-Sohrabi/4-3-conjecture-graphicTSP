import Poly.LayoutAdjacency
import Poly.OuterDirectScripts

/-! # Reachability away from a physical site

The tape can order either endpoint first. Its positions distinguish
the original physical labels, including any parallel ones. -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a b : E → Fin n}
    {G : MGraph} {v i j : Fin n} {e f : E} {U : Finset E} {s : List ℕ} {r : Rows}


def adjacency (G : MGraph) : Rows :=
  rows G.verts.length (G.edges.map fun z => (z,z))

def outside (G : MGraph) (v i j : ℕ) :=
  (component (adjacency G) (avoid G.verts v) i).contains j

def touches (G : MGraph) (v e : ℕ) :=
  (G.endsN e).1 == v || (G.endsN e).2 == v

def away (G : MGraph) (v e : ℕ) :=
  if (G.endsN e).1 == v then (G.endsN e).2 else (G.endsN e).1

section
variable {α : Type} {D : α ↪ List Bool} {p : α → MGraph} {i j v e : α → ℕ}

@[fun_prop] theorem adjacency_time (hp : ComputableInPolyTime p D encMGraph) :
    ComputableInPolyTime (fun x => adjacency (p x)) D ER := by
  unfold adjacency
  apply rows_time
  · fun_prop
  unfold ET EP
  fun_prop

@[fun_prop] theorem outside_time (hp : ComputableInPolyTime p D encMGraph)
    (hv : ComputableInPolyTime v D encUnary) (hi : ComputableInPolyTime i D encUnary)
    (hj : ComputableInPolyTime j D encUnary) :
    ComputableInPolyTime (fun x => outside (p x) (v x) (i x) (j x)) D encBool := by
  unfold outside
  fun_prop

@[fun_prop] theorem touches_time (hp : ComputableInPolyTime p D encMGraph)
    (hv : ComputableInPolyTime v D encUnary) (he : ComputableInPolyTime e D encUnary) :
    ComputableInPolyTime (fun x => touches (p x) (v x) (e x)) D encBool := by
  unfold touches
  fun_prop

@[fun_prop] theorem away_time (hp : ComputableInPolyTime p D encMGraph)
    (hv : ComputableInPolyTime v D encUnary) (he : ComputableInPolyTime e D encUnary) :
    ComputableInPolyTime (fun x => away (p x) (v x) (e x)) D encUnary := by
  unfold away
  fun_prop

end

structure Tape {n : ℕ} {E : Type} (a b : E → Fin n) (G : MGraph) where
  idx : E ≃ G.Edge
  verts : G.verts = List.range n
  ends : ∀ e, G.ends (idx e) = ((a e).val,(b e).val) ∨
    G.ends (idx e) = ((b e).val,(a e).val)
  ne : ∀ e, a e ≠ b e

namespace Tape

variable (D : Tape a b G)
def pos (e : E) := (D.idx e).val
def asEnds (a b : E → Fin n) : Ends (Fin n) E := ⟨a,b⟩

omit [Fintype E] [DecidableEq E] in
theorem injective : Function.Injective D.pos :=
  fun _ _ h => D.idx.injective (Fin.ext h)

omit [Fintype E] [DecidableEq E] in
theorem positions (j : ℕ) : j ∈ Outer.indices G ↔ ∃ e, D.pos e = j := by
  constructor
  · intro hj
    obtain ⟨u,hu⟩ := D.idx.surjective ⟨j,List.mem_range.mp hj⟩
    exact ⟨_,congrArg Fin.val hu⟩
  rintro ⟨u,rfl⟩
  exact List.mem_range.mpr (D.idx u).isLt

include D
omit [Fintype E] [DecidableEq E] in
theorem reads : Read Fin.val G.verts (adjacency G) (Separation.graph (asEnds a b)) := by
  refine ⟨Fin.val_injective,?_,?_⟩
  · intro k
    rw [D.verts,List.mem_range]
    exact ⟨fun hk => ⟨⟨_,hk⟩,rfl⟩,by rintro ⟨x,rfl⟩;exact x.isLt⟩
  intro i j
  have hn : G.verts.length = n := by simp [D.verts]
  rw [adjacency,row_joined (x:=i.val) (y:=j.val) (by rw [hn];exact i.isLt) (by rw [hn];exact j.isLt)]
  simp only [joined,Bool.and_eq_true,bne_iff_ne,Fin.val_injective.ne_iff,List.any_eq_true,List.mem_map,
    Bool.or_eq_true,beq_iff_eq]
  change _ ↔ i ≠ j ∧ ∃ e, (asEnds a b).joins e i j
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,he⟩
    obtain ⟨u,rfl⟩ := List.mem_iff_get.mp hz
    obtain ⟨e,rfl⟩ := D.idx.surjective u
    change G.ends (D.idx e) = _ ∨ G.ends (D.idx e) = _ at he
    refine ⟨e,?_⟩
    rcases D.ends e with h|h <;> rw [h] at he <;>
      simp only [Prod.mk.injEq,Fin.val_inj] at he <;>
      simp only [Ends.joins,asEnds] <;> tauto
  rintro ⟨e,he⟩
  refine ⟨_,⟨_,G.edges.get_mem (D.idx e),rfl⟩,?_⟩
  change G.ends (D.idx e) = _ ∨ G.ends (D.idx e) = _
  simp only [asEnds,Ends.joins] at he
  rcases D.ends e with h|h <;> rw [h] <;> simp only [Prod.mk.injEq,Fin.val_inj] <;> tauto

omit [Fintype E] [DecidableEq E] in
theorem contact :
    touches G v.val (D.pos e) ∧ away G v.val (D.pos e) = i.val ↔ Touch a b v e i := by
  have hh : G.endsN (D.pos e) = G.ends (D.idx e) := by
    simp [MGraph.endsN,MGraph.ends,pos,List.getD_eq_getElem?_getD]
  have hn := D.ne e
  unfold touches away Touch
  rcases D.ends e with h|h <;> rw [hh,h] <;>
    simp only [Bool.or_eq_true,beq_iff_eq,Fin.val_inj] <;> split <;> grind

end Tape
end Poly.Layout.Mandate
