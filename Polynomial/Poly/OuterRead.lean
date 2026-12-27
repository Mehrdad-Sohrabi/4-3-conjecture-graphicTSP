import Poly.OuterRepresentation

/-! # The stem-projection map preserves every original edge marginal -/
namespace Poly.Outer
open GraphicTSP Finset Poly.Coupling Poly.Coupling.Stack Poly.Coupling.Stack.Bits
open Poly.Kernel

variable {V F : Type} {a b : F → V} {G : MGraph} {R : Table} {p : Law Bits.Vector}
    {d : Encoding a b G} {P : V → Finset F}

def sourceIndex (G : MGraph) (p : Law Bits.Vector) : Idx (project G p) ≃ Idx p :=
  finCongr (Law.length_map _ _)

theorem source_cell (i : Idx (project G p)) :
    (project G p).cells.get i =
      ⟨Bits.read (indices G) (p.cells.get (sourceIndex G p i)).value,
       (p.cells.get (sourceIndex G p i)).mass⟩ := by
  obtain ⟨i,hi⟩ := i
  simp [project,Law.map,sourceIndex]
  constructor <;> rfl

theorem same_weight (i : Idx (project G p)) :
    weight (project G p) i = weight p (sourceIndex G p i) := by
  unfold weight
  rw [source_cell]
  rfl

theorem source_bit (G : MGraph) (x : Bits.Vector) (e : G.Edge) :
    G.bits (Bits.read (indices G) x) e = G.bits x e := by
  simp [MGraph.bits,Bits.read,indices,List.getD_eq_getElem?_getD,e.isLt]

theorem project_marginals {m : ℕ} (hp : BitLaw p m) (hm : G.edges.length ≤ m) :
    BitLaw (project G p) G.edges.length := by
  refine ⟨hp.valid.map _,?_,?_⟩
  · intro z hz
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    simp [Bits.read,indices]
  intro i hi
  rw [← hp.marg i (hi.trans_le hm),project,Law.prob_mean,Law.mean_map,Law.prob_mean]
  refine p.mean_congr (fun z _ => ?_)
  have he : bit i (Bits.read (indices G) z.value) = bit i z.value :=
    source_bit G _ ⟨i,hi⟩
  rw [he]

namespace Requests
open Gap.Labelled Gap.Missing
variable (h : Requests d R P) [DecidableEq F]

theorem project_row (i : Idx (project G p)) :
    d.row (project G p) i =
      fun e => h.encoding.row p (sourceIndex G p i) (.inl e) := by
  funext e
  rw [Encoding.row,source_cell]
  exact source_bit G _ (d.idx e)

variable [Fintype V] [DecidableEq V] [Fintype F]
include h

theorem joint_bitLaw (hl : ∀ e, a e ≠ b e) (hs : Bundle P a b) (hb : noBridge a b) :
    BitLaw (joint (G,R)) G.edges.length :=
  project_marginals (h.split_spec hl hs hb).bitLaw
    (by rw [shape];exact Nat.le_add_right _ _)

theorem joint_size (hl : ∀ e, a e ≠ b e) (hs : Bundle P a b) (hb : noBridge a b) :
    let m := 3 * (G.edges.length + G.verts.length)
    (joint (G,R)).cells.length ≤ m+2 ∧
      (joint (G,R)).den.size ≤ 3 + m.size * (m+1) := by
  have he := h.split_spec hl hs hb
  have hi : 3 * (split (G,R)).edges.length ≤ 3 * (G.edges.length + G.verts.length) := by
    rw [shape]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (List.length_filter_le _ _) _)
  dsimp only [joint,project]
  rw [Law.length_map]
  exact ⟨he.rows.trans (Nat.add_le_add_right hi _),he.bits.trans (Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.size_le_size hi) (Nat.add_le_add_right hi _)) _)⟩

end Requests
end Poly.Outer
