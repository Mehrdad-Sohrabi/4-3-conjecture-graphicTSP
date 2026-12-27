import Poly.RedRunRemnant

/-! # A funded patch containing the ordinary departure -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source Gap.Lines
open scoped Classical

namespace RedPlan
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  {p c a x y q : V} {C U Y Z S : Finset V} {act : V → Prop}

variable {r : V}
local notation "W" => (insert r Y)
local notation "K" => (Blocks.part G W)
local notation "P" => (Leaf.port r Y)

theorem leaf_prepared (h : Residual G p a c x r Y C act) (hg : Components G p a C act) (b : Leaf G r c x Y)
    (ht : Triangles G C) : Poly.Unlock.Seam.Prepared K P b.tip := by
  refine ⟨h.piece hg b,?_⟩
  by_cases hn : ∃ i, (neigh K i).card = 3
  · exact .inl hn
  have hp := h.piece hg b
  have deg (i : ↥W) : (neigh K i).card = 2 := by
    by_cases hep : i = P
    · exact hep.symm ▸ hp.left
    have hlo := hp.base {i} i (mem_univ _) (mem_singleton_self _) P (mem_univ _)
      (by simp [Ne.symm hep])
    rw [Shore.singleton] at hlo
    have hhi : (neigh K i).card ≤ 3 := hp.subcubic i
    have hno : (neigh K i).card ≠ 3 := fun h' => hn ⟨_,h'⟩
    omega
  obtain ⟨j,hj,he⟩ := h.first hg b
  have hjx : j = b.tip := (hj.resolve_left he.ne.symm).resolve_right fun he => hn ⟨_,he⟩
  subst j
  refine .inr ⟨deg,he,?_⟩
  by_contra! hlt
  have hsmall (i : ↥W) : neigh K i = univ.erase i := by
    have hsub : neigh K i ⊆ univ.erase i := fun j hj =>
      mem_erase.mpr ⟨(mem_neigh.mp hj).ne.symm,mem_univ _⟩
    apply eq_of_subset_of_card_le hsub
    rw [card_erase_of_mem (mem_univ _),card_univ,deg]; omega
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp (show 1 < (neigh K P).card by rw [deg]; decide)
  have aux (y : ↥W) (hy : y ∈ neigh K P) : y = b.tip := by
    by_contra hyx
    have hyp := (mem_neigh.mp hy).ne.symm
    have hxy := mem_neigh.mp (show y ∈ neigh K b.tip by rw [hsmall]; exact mem_erase.mpr ⟨hyx,mem_univ _⟩)
    have hcy := h.core hg b y (ht _ _ _ (mem_neigh.mp hy).symm he hxy)
    exact hn ⟨_,(hcy.resolve_left hyp).resolve_left hyx⟩
  exact hjk ((aux _ hj).trans (aux _ hk).symm)

theorem leaf_size (h : Residual G p a c x r Y C act) (b : Leaf G r c x Y) :
    Shore.d G W = 2 := by
  have hp := Shore.partition G (show Disjoint Y {r} by simpa using b.endpt)
  have he : flow G Y {r} = 2 := by
    have eq : neigh G r ∩ Y = Y.filter (G.Adj r) := by ext; simp [mem_neigh,and_comm]
    rw [Shore.swap,flow,sum_singleton,← h.contacts,eq,card_filter]
    rfl
  rw [he,h.branch.boundary,Shore.singleton,h.cubic,union_comm,singleton_union] at hp
  omega

theorem leaf_table (h : Residual G p a c x r Y C act) (hg : Components G p a C act)
    (ht : Triangles G C) (b : Leaf G r c x Y)
    {n : ℕ} (e : Fin n ≃ V) {A : Trim.Rows} (hA : Trim.Codes A (G.comap e)) :
    Detached.Realized e G W (Detached.list A) := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (neigh G r \ Y).card by rw [b.remaining]; decide)
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  have he := mem_neigh.mp hy
  have hc : c ∉ insert r Y := by simp [b.before,b.distinct.symm]
  have hy'' : y ∉ insert r Y := by simp [hy',he.ne.symm]
  exact Detached.realize hA hg.base (leaf_size h b) b.different hy'' hc he.symm b.head
    (leaf_prepared h hg b ht)

end RedPlan
end Poly.Layout.Physical
