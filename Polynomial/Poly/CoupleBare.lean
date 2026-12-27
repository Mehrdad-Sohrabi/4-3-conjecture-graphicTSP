import Poly.CoupleTerminal

/-! # Canonical edge arrays without subdivisions

No geometric witness needs to be supplied when the physical graph
already contains exactly the edges surviving the deletion of the
distinguished dummy or hub. A frame is built directly from the array.
-/

namespace Poly.Coupling.Source
open GraphicTSP Stack Stack.Bits Physical Finset

abbrev Points (G : MGraph) := ↥G.verts.toFinset
abbrev Used (G : MGraph) (x : List Bool) := {e // G.bits x e = true}

variable {G J : MGraph}

def raw (h : G.WF) (x : List Bool) : Multi (Points G) (Used G x) where
  a i := ⟨(G.ends i.val).1,List.mem_toFinset.mpr (h.fst_mem _)⟩
  b i := ⟨(G.ends i.val).2,List.mem_toFinset.mpr (h.snd_mem _)⟩

def arrayRecord (h : G.WF) (x : List Bool) : Record G x (raw h x) :=
  ⟨Equiv.refl _,Equiv.refl _,fun _ => rfl⟩

def bare (h : G.WF) (x : List Bool) (p q : Points G) :
    Realization (Points G) G x 0 0 where
  E := Used G x
  W := Points G
  D := Used G x
  M := raw h x
  H := raw h x
  f := id
  p := p
  q := q
  trace := .nil
  record := arrayRecord h x

theorem raw_marks (h : G.WF) (x : List Bool) (f : Cost) :
    total (raw h x) Subtype.val f = marks G x f := by
  let g (e : G.Edge) := f (G.ends e).1 (G.ends e).2
  change ∑ e : Used G x, g e.val = _
  rw [← Finset.sum_subtype (univ.filter fun e => G.bits x e = true) (by simp) g]
  rw [Finset.sum_filter]
  rfl

def positions (G : MGraph) (k : ℕ) := (List.range G.edges.length).map (k+·)

theorem positions_ok {i k : ℕ} (hi : i ∈ positions G k) :
    i < k + G.edges.length := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact Nat.add_lt_add_left (List.mem_range.mp hj) _

theorem read_marks (G : MGraph) (x : List Bool) (k : ℕ) (f : Cost) :
    amount G.edges x f k = marks G (Bits.read (positions G k) x) f := by
  rw [marks_list,amount]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  simp [bit,Bits.read,positions,List.getD_eq_getElem?_getD,hi',MGraph.endsN]

theorem extended_marks (G : MGraph) (z : List Bool) (J : MGraph) (f : Cost)
    (L : List (ℕ × ℕ)) (he : J.edges = L ++ G.edges) :
    marks J z f = amount L z f 0 + marks G (Bits.read (positions G L.length) z) f := by
  have hj : marks J z f = amount J.edges z f 0 := by
    rw [marks_list]
    simp only [amount,zero_add]
    rfl
  rw [hj,he,amount_append,read_marks]

theorem live_empty {σ : Type} (F : Flags σ) :
    live (subdivisionBits (s:=0) Fin.elim0) F = 0 := by simp [live]

end Poly.Coupling.Source
