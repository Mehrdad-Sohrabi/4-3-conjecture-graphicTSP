import Poly.OuterLaw
import Poly.KernelLaw
import Gap.AccountsGates
import Gap.SourceSplit

/-! # Reading the exact outer law on an arbitrary labelled edge type

The index of a row is its position in the output list. No equivalence
classes of equal masks are formed. An encoding stores the correspondence
between physical edges and list indices, so parallel labels stay distinct.
-/
namespace Poly.Outer
open GraphicTSP Finset Gap.Labelled
open Poly.Coupling Poly.Coupling.Stack Poly.Coupling.Stack.Bits Poly.Kernel

variable {p : Law Bits.Vector} {G : MGraph}

theorem Spec.pos (h : Spec G p) (i : Idx p) : 0 < weight p i := by
  have hi := h.bitLaw.valid.positive _ (p.cells.get_mem i)
  have hd := h.bitLaw.valid.den_pos
  unfold weight
  positivity

theorem Spec.total (h : Spec G p) : ∑ i, weight p i = 1 := by
  have hd : (p.den : ℝ) ≠ 0 := by exact_mod_cast h.bitLaw.valid.den_pos.ne'
  have hs := real_score p (fun _ => 1)
  rw [show score (fun _ => 1) p.cells = p.den from h.bitLaw.valid.mass,div_self hd] at hs
  simpa using hs

theorem Spec.marginal (h : Spec G p) (e : G.Edge) :
    (∑ i, if G.bits (p.cells.get i).value e then weight p i else 0) = 2 / 3 := by
  have ht := h.bitLaw.marg e.val e.isLt
  have hr := congrArg (Rat.cast (K:=ℝ)) ht
  rw [Law.prob] at hr
  push_cast at hr
  rw [← hr,← real_score]
  refine sum_congr rfl ?_
  intro i _
  simp [MGraph.bits,indicator,bit,mul_ite]

structure Encoding {V E : Type} (a b : E → V) (G : MGraph) where
  name : V ↪ ℕ
  idx : E ≃ G.Edge
  nodup : G.verts.Nodup
  vertices : ∀ i, i ∈ G.verts ↔ ∃ v, name v = i
  ends : ∀ e, G.ends (idx e) = (name (a e),name (b e))

namespace Encoding
variable {V E : Type} {a b : E → V} (d : Encoding a b G)

theorem vertex (v : V) : d.name v ∈ G.verts := (d.vertices _).mpr ⟨v,rfl⟩

include d in
theorem wf (hl : ∀ e, a e ≠ b e) : G.WF := by
  refine ⟨d.nodup,?_⟩
  intro p hp
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
  obtain ⟨e,rfl⟩ := d.idx.surjective j
  change (G.ends (d.idx e)).1 ∈ G.verts ∧ (G.ends (d.idx e)).2 ∈ G.verts ∧
    (G.ends (d.idx e)).1 ≠ (G.ends (d.idx e)).2
  rw [d.ends]
  exact ⟨d.vertex _,d.vertex _,d.name.injective.ne (hl e)⟩

variable [Fintype V] [DecidableEq V] [Fintype E]
include d

omit [Fintype E] in
theorem no_bridge (hb : noBridge a b) : G.NoBridge := by
  classical
  intro f
  obtain ⟨e,rfl⟩ := d.idx.surjective f
  rw [d.ends]
  let R := G.Linked (fun i => i ≠ d.idx e)
  let S := univ.filter fun v : V => R (d.name (a e)) (d.name v)
  have he : a e ∈ S := mem_filter.mpr ⟨mem_univ _,MGraph.Linked.refl _ _⟩
  change R (d.name (a e)) (d.name (b e))
  by_contra hn
  obtain ⟨k,hk,hcross⟩ := hb S e he (fun hy => hn (mem_filter.mp hy).2)
  have hl : R (d.name (a k)) (d.name (b k)) := by
    have ht := MGraph.linked_ends (G:=G) (S:=fun j => j ≠ d.idx e) (e:=d.idx k)
      (d.idx.injective.ne hk)
    rw [d.ends] at ht
    exact ht
  have hm : a k ∈ S ↔ b k ∈ S :=
    ⟨fun ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans hl⟩,
     fun hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.trans hl.symm⟩⟩
  tauto

omit [Fintype V] in
theorem degree (v : V) (m : G.Edge → ℕ) :
    G.degOf m (d.name v) = ∑ e ∈ inc a b v, m (d.idx e) := by
  rw [MGraph.degOf,← d.idx.sum_comp,inc,sum_filter]
  refine sum_congr rfl ?_
  intro e _
  simp [MGraph.Incident,d.ends,d.name.injective.eq_iff]

def row (p : Law Bits.Vector) (i : Idx p) (e : E) : Bool :=
  G.bits (p.cells.get i).value (d.idx e)

omit [Fintype V] in
theorem valid_of_spec (h : Spec G p) (i : Idx p) :
    Gap.Source.Valid a b (d.row p i) := by
  intro v
  have he := h.even _ (p.cells.get_mem i) _ (d.vertex v)
  have hm := h.marked _ (p.cells.get_mem i) (d.name v)
  rw [d.degree] at he
  rw [MGraph.deg_eq_degOf_one,d.degree,d.degree] at hm
  unfold Gap.Source.chosen
  rw [card_filter]
  simp only [MGraph.ind,Pi.one_apply,sum_const,smul_eq_mul,mul_one] at he hm
  exact ⟨he,hm⟩

omit [Fintype V] in
theorem accounts_of_spec (h : Spec G p) :
    Gap.Accounts.Law a b (weight p) (d.row p) :=
  ⟨fun i => (h.pos i).le,h.total,fun i v => (d.valid_of_spec h i v).1,
    fun e => h.marginal (d.idx e)⟩

theorem valid (hl : ∀ e, a e ≠ b e) (hb : noBridge a b) (i : Idx (law G)) :
    Gap.Source.Valid a b (d.row (law G) i) :=
  d.valid_of_spec (spec (d.wf hl) (d.no_bridge hb)) i

theorem accounts (hl : ∀ e, a e ≠ b e) (hb : noBridge a b) :
    Gap.Accounts.Law a b (weight (law G)) (d.row (law G)) :=
  d.accounts_of_spec (spec (d.wf hl) (d.no_bridge hb))

end Encoding
end Poly.Outer
