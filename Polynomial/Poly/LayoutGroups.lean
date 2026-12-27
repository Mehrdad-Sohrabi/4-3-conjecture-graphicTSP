import Poly.LayoutRemote

/-! # Correctness of the off-tree partition, attachment and virtual centers -/
namespace Poly.Layout
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical

variable {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}

theorem Read.conn [Fintype V] (h : Read I vs A G) (x y : V) :
    I y ∈ component A vs (I x) ↔ G.Reachable x y := by
  constructor
  · exact h.propagate (List.Subset.refl _) (G.Reachable x) SimpleGraph.Reachable.rfl
      (fun _ _ _ _ he hu => hu.trans he.reachable)
  intro hh
  rw [SimpleGraph.reachable_iff_reflTransGen] at hh
  induction hh with
  | refl => exact comp_self (h.named _)
  | tail _ he ih => exact h.component_step (h.named _) he ih

structure Carved (I : V → ℕ) (vs : List ℕ) (A : Rows) (G : SimpleGraph V)
    (w : Wood) (T : Links.Tree V) (D : V → Prop) : Prop where
  graph : Read I vs A G
  trunk : TreeRead (fun x => I x.val) w (T.pruned D)

namespace Carved
variable (h : Carved I vs A G w T D)
include h

theorem off (x : V) : I x ∈ remote vs w ↔ ¬T.Kept D x := by
  have hx : I x ∈ vs := (h.graph.names _).mpr ⟨x,rfl⟩
  rw [remote,List.mem_filter,and_iff_right hx,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,h.trunk.names]
  constructor
  · exact fun he hx => he ⟨⟨_,hx⟩,rfl⟩
  rintro hn ⟨v,hv⟩
  exact hn (h.graph.inj hv ▸ v.property)

theorem deleted : Read (fun i => I i.val) (remote vs w) A (T.deleted D G) := by
  refine ⟨h.graph.inj.comp Subtype.val_injective,?_,fun i j => h.graph.adj i.val j.val⟩
  intro i
  constructor
  · intro hi
    obtain ⟨x,rfl⟩ := (h.graph.names i).mp (List.mem_filter.mp hi).1
    exact ⟨⟨x,(h.off x).mp hi⟩,rfl⟩
  rintro ⟨x,rfl⟩
  exact (h.off x.val).mpr x.property

variable [Fintype V]

theorem same (x y : T.Remote D) :
    I y.val ∈ groupAt A vs w (I x.val) ↔ T.group D G y = T.group D G x := by
  rw [groupAt,h.deleted.conn x y]
  exact ⟨fun he => SimpleGraph.ConnectedComponent.sound he.symm,
         fun he => SimpleGraph.ConnectedComponent.exact he.symm⟩

theorem anchor_iff (site : V → V → K) (x : T.Remote D) (v : T.KeptV D) (z : V) :
    I z ∈ landing A vs w (I x.val) (I v.val) ↔
      z ∈ (T.pieces D G site).off (T.group D G x) ∧ G.Adj v.val z := by
  simp only [landing,List.mem_filter,h.off,Bool.and_eq_true,List.contains_iff_mem,h.graph.adj]
  constructor
  · rintro ⟨hz,hm,he⟩
    exact ⟨⟨hz,(h.same x ⟨z,hz⟩).mp hm⟩,he⟩
  rintro ⟨⟨hz,hm⟩,he⟩
  exact ⟨hz,(h.same x ⟨z,hz⟩).mpr hm,he⟩

theorem touch_iff (site : V → V → K) (x : T.Remote D) (v : T.KeptV D) :
    I v.val ∈ touching A vs w (I x.val) ↔
      (T.pieces D G site).touches (T.group D G x) v := by
  rw [touching,List.mem_filter,and_iff_right (h.trunk.named v),populated]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨z,rfl⟩ := (h.deleted.names i).mp (List.mem_filter.mp hi).1
    exact ⟨_,(h.anchor_iff site x v z.val).mp hi⟩
  rintro ⟨z,hz⟩
  exact ⟨_,(h.anchor_iff site x v z).mpr hz⟩

theorem congr (x y : T.Remote D) (he : T.group D G x = T.group D G y) :
    centerAt A vs w (I x.val) = centerAt A vs w (I y.val) := by
  have heq (i) : landing A vs w (I x.val) i = landing A vs w (I y.val) i := by
    apply List.filter_congr
    intro j hj
    obtain ⟨z,rfl⟩ := (h.deleted.names j).mp hj
    exact Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true,List.contains_iff_mem,h.same,he])
  simp only [centerAt,touching,heq]

end Carved
end Poly.Layout
