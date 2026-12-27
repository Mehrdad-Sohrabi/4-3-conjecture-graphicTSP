import Poly.OuterSaturation
import Poly.OuterProjection

/-! # The simultaneous outer law

The input contains only the labelled graph. Every marginal is exactly
two thirds and every row simultaneously saturates all degree-three
vertices. Parallel edges remain distinct. There is no connectivity or
nonempty-graph assumption.
-/

namespace Poly.Outer
open GraphicTSP GraphicTSP.TwoThirds
open Poly.Coupling Poly.Coupling.Stack Poly.Coupling.Stack.Bits Poly.Matching.Graph
variable {p : Law Bits.Vector} {G : MGraph}

structure Spec (G : MGraph) (p : Law Bits.Vector) : Prop where
  bitLaw : BitLaw p G.edges.length
  even : ∀ z ∈ p.cells, G.IsEvenSet (G.bits z.value)
  marked : ∀ z ∈ p.cells, ∀ v, G.deg v = 3 → G.degOf (G.ind (G.bits z.value)) v = 2
  rows : p.cells.length ≤ 3 * G.edges.length + 2
  bits : p.den.size ≤ 3 + (3 * G.edges.length).size * (3 * G.edges.length + 1)

theorem Spec.evenOn (h : Spec G p) {D : List ℕ} (hd : ∀ v ∈ D, G.deg v = 3) :
    ∀ z ∈ p.cells, G.EvenOn D (G.bits z.value) :=
  fun z hz => ⟨h.even z hz,fun v hv => h.marked z hz v (hd v hv)⟩

theorem vacant_spec (hg : G.WF) (hd : G.edges.isEmpty) : Spec G vacant := by
  have he : G.edges.length = 0 := by simp [List.isEmpty_iff.mp hd]
  have hp : BitLaw vacant G.edges.length := by
    rw [he]
    exact ⟨⟨by decide,by simp [Positive,vacant],rfl⟩,by simp [vacant],by simp⟩
  have hv (z) (_ : z ∈ vacant.cells) : G.IsEvenSet (G.bits z.value) := by
    intro v _
    have : IsEmpty G.Edge := ⟨fun e => by have := e.isLt;omega⟩
    simp [MGraph.degOf]
  refine ⟨hp,hv,saturated hg hp hv,?_,?_⟩ <;> rw [he] <;> decide

theorem spec (hg : G.WF) (hn : G.NoBridge) : Spec G (law G) := by
  unfold law
  split
  · rename_i hd
    exact vacant_spec hg hd
  rename_i hd
  have he := size hg hn
  have hi : 1 ≤ (inflate G).edges.length := by
    have ht : 0 < G.edges.length := List.length_pos_iff.mpr
      (fun h => hd (by simp [h]))
    omega
  have hh : ∀ v ∈ G.verts, G.deg v ≠ 1 := fun v _ => deg_ne_one hg hn v
  have hw := inflate_wf hg hh
  have hc := inflate_isCubic hg hh
  have hb := noBridge_inflate hg hn
  have hl := ordinaryMachine_spec hw hi hc hb
  have hu := Source.leaf_bits hl
  have hf := Source.leaf_factors hw hc hb hl
  have hp : BitLaw (project G (uniformFactors (inflate G))) G.edges.length := preserve hu
  have hv (z) (hz : z ∈ (project G (uniformFactors (inflate G))).cells) :
      G.IsEvenSet (G.bits z.value) := by
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp hz
    exact project_even hg hn (Source.factor_degree hf u hu')
  refine ⟨hp,hv,saturated hg hp hv,?_,?_⟩
  · rw [project,Law.length_map,← he]
    exact hf.rows
  rw [← he]
  exact hf.bits

theorem evenOn (hg : G.WF) (hn : G.NoBridge) {D : List ℕ} (hd : ∀ v ∈ D, G.deg v = 3) :
    ∀ z ∈ (law G).cells, G.EvenOn D (G.bits z.value) :=
  (spec hg hn).evenOn hd

end Poly.Outer
