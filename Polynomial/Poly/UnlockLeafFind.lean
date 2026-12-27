import Poly.UnlockPrepare

/-! # Finding the leaf on the original adjacency lists -/
namespace Poly.Unlock.Bud
open Finset Gap Gap.Shore Gap.Slots Gap.Source Gap.Source.Leaf Gap.Blocks
open Poly.Unlock.Seam Poly.Block Poly.Trim
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {p a r c x : V} {C Y : Finset V} {eff : V → Prop}

section
variable (h : Residual G p a c x r Y C eff)
include h
local notation "W" => (insert r Y)
local notation "K" => (part G W)
local notation "P" => (Leaf.port r Y)
theorem eligible (hg : Components G p a C eff) (b : Leaf G r c x Y)
    (ht : Triangles G C) : Prepared K P b.tip := by
  have hp := h.piece hg b
  refine ⟨hp,?_⟩
  by_cases hn : ∃ i, (neigh K i).card = 3
  · exact .inl hn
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

end

theorem found {A : Rows} {f : Fin n ≃ V} (hA : Codes A (G.comap f))
    (hg : ConnectedOn G univ 2) (h : Leaf G r c x Y) :
    ∃ d : V,
      let P := argument A f d c r x
      Located f (insert r Y) (within P) ∧ Located f Yᶜ (coords f r :: away P) := by
  obtain ⟨d,hd⟩ := card_eq_one.mp h.remaining
  obtain ⟨he,hy⟩ := mem_sdiff.mp (show d ∈ neigh G r \ Y by rw [hd];simp)
  have hr := mem_neigh.mp he
  let W := insert r Y
  have hdw : d ∉ W := by simp [W,hr.ne.symm,hy]
  have hcw : c ∉ W := by simp [W,h.distinct.symm,h.before]
  have hrw : r ∈ W := mem_insert_self _ _
  have hxw : x ∈ W := mem_insert_of_mem h.after
  have hcut (i : V) (hi : i ∉ W) (j : V) (hj : j ∈ W) (hij : G.Adj i j) :
      (i = d ∧ j = r) ∨ (i = c ∧ j = x) := by
    have hi' := (not_or.mp (mt mem_insert.mpr hi))
    rcases mem_insert.mp hj with rfl|hj
    · have hm : i ∈ neigh G j \ Y := mem_sdiff.mpr ⟨mem_neigh.mpr hij.symm,hi'.2⟩
      rw [hd] at hm
      exact .inl ⟨mem_singleton.mp hm,rfl⟩
    exact .inr (h.only _ hi'.2 hi'.1 _ hj hij)
  have hS : Shore.d G W = 2 := by
    let F := (W ×ˢ Wᶜ).filter (fun e => G.Adj e.1 e.2)
    have hh : F.card = Shore.d G W := by
      rw [Shore.d,Gap.cut]
      unfold F
      rw [card_filter,sum_product];rfl
    have hf : F = {(r,d),(x,c)} := by
      apply Subset.antisymm
      · rintro ⟨j,i⟩ hij
        obtain ⟨hh,hg⟩ := mem_filter.mp hij
        obtain ⟨hj,hi⟩ := mem_product.mp hh
        simp only [mem_insert,mem_singleton,Prod.mk.injEq]
        exact (hcut _ (mem_compl.mp hi) _ hj hg.symm).imp And.symm And.symm
      exact insert_subset (mem_filter.mpr ⟨mem_product.mpr ⟨hrw,mem_compl.mpr hdw⟩,hr⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hxw,mem_compl.mpr hcw⟩,h.head.symm⟩))
    have hne : r ≠ x := (ne_of_mem_of_not_mem h.after h.endpt).symm
    rw [← hh,hf];simp [hne]
  obtain ⟨hi,ho⟩ := locate hA hS hg hdw hcw hrw hxw hcut
  refine ⟨d,hi,⟨List.nodup_cons.mpr ⟨mt (ho.match' _).mp (not_not.mpr hrw ∘ mem_compl.mp),ho.clean⟩,?_,?_⟩⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact (f.symm r).isLt
    exact ho.bounded _ hj
  intro j
  have hh : coords f j = coords f r ↔ j = r := by simp [coords,Fin.val_inj]
  rw [List.mem_cons,ho.match',mem_compl,hh,mem_compl]
  simp only [W,mem_insert]
  by_cases he : j = r
  · subst j;simp [h.endpt]
  tauto

end Poly.Unlock.Bud
