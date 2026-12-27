import Gap.EarAssembly
import Gap.QuotientLocal
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Numbering each ordinary member around its actual cycle -/
noncomputable section
namespace Gap.Ear
open Finset SimpleGraph Slots Contraction
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma cyclic (hc : G.Connected) (hd : ∀ i, (neigh G i).card = 2) :
    ∃ n, ∃ e : Fin n ≃ V, ∀ i, G.Adj (e i) (e (finRotate n i)) := by
  obtain ⟨v⟩ := hc.nonempty
  let c := G.connectedComponentMk v
  have hv (i) : i ∈ c.supp := (c.mem_supp_iff i).mpr (ConnectedComponent.sound (hc i v))
  have hcyc : G.IsCycles := by
    intro u _
    have he : G.neighborSet u = ↑(neigh G u) := by ext i; simp
    rw [he,Set.ncard_coe_finset,hd]
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (neigh G v).card by rw [hd];decide)
  obtain ⟨p,hp,hs⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (hv v)
    ⟨w,mem_neigh.mp hw⟩
  let f (i : Fin p.length) := p.getVert i.val
  have hf : Function.Bijective f := by
    refine ⟨fun i j he => Fin.ext (hp.getVert_injOn' i.isLt j.isLt he),?_⟩
    intro i
    have hi : i ∈ p.support := p.mem_verts_toSubgraph.mp (by rw [hs];exact hv _)
    obtain ⟨n,hn,hne⟩ := Walk.mem_support_iff_exists_getVert.mp hi
    rcases hne.eq_or_lt with rfl|hlt
    · have := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
      exact ⟨⟨0,by omega⟩,by change p.getVert 0 = i; simpa using hn⟩
    exact ⟨⟨n,hlt⟩,hn⟩
  refine ⟨_,Equiv.ofBijective f hf,?_⟩
  intro i
  change G.Adj (p.getVert i.val) (p.getVert (finRotate _ i).val)
  have he := p.adj_getVert_succ i.isLt
  rw [Circle.step_val]
  split
  · rename_i heq
    rw [heq,p.getVert_length] at he
    rwa [p.getVert_zero]
  exact he

variable [DecidableEq V] {C : Cover G} {A : C.Piece}

lemma not_plain (h : C.Ordinary A) : ¬ Contraction.Plain A := by
  intro hp
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp (show 1 < (fiber A).card from
    lt_of_lt_of_le (by decide) (C.ordinary_size h))
  exact hn (hp _ _ (mem_fiber.mp hi) (mem_fiber.mp hj))

lemma order (h : C.Ordinary A) :
    ∃ e : Fin (fiber A).card ≃ ↥(fiber A),
      ∀ i, G.Adj (e i).val (e (finRotate _ i)).val := by
  have hd (v : ↥(fiber A)) : (neigh (inside A) v).card = 2 := by
    have hq : C.owner v.val = A := mem_fiber.mp v.property
    have hn : ¬Contraction.Plain (C.owner v.val) := hq.symm ▸ not_plain h
    have ho : ¬C.Corner v.val := fun hh =>
      C.cycle_avoids_ring h.1 v.property ⟨_,rfl,hh⟩
    rw [member_degree,(C.noncorner hn ho).2,(C.noncorner hn ho).1]
  have hcard : 3 ≤ Fintype.card ↥(fiber A) := by
    rw [Fintype.card_coe]
    exact le_trans (by decide) (C.ordinary_size h)
  have hc := (member_twoConnected C.subcubic A).connected hcard
  obtain ⟨n,e,he⟩ := cyclic hc hd
  have hn := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_coe] at hn
  subst n
  exact ⟨e,fun i => C.packing_host (he i)⟩

end Gap.Ear
