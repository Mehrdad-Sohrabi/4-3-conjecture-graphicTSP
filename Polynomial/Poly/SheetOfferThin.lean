import Poly.SheetCheckResult
import Poly.QuietSheetResult
import Poly.DualRunResult
import Poly.TrimBonusOrder
import Poly.PruneBridgeThin
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block Gap.Slots
variable {p q : ↥(fiber k)}

namespace Offer
variable {x y c : ↥(fiber k)} {s : Trio}

/-- A subgraph that preserves connectivity across every two-edge cut
    must retain each of the two edges of such a cut. -/
theorem boundary {V : Type} [Fintype V] [DecidableEq V] {H J : SimpleGraph V}
    (hj : J ≤ H) (hb : Shore.ConnectedOn J univ 2) {U : Finset V}
    (hu : Shore.d H U = 2) {a b : V} (ha : a ∈ U) (hb' : b ∉ U) (he : H.Adj a b) :
    J.Adj a b := by
  let E (A : SimpleGraph V) := (U ×ˢ Uᶜ).filter fun p => A.Adj p.1 p.2
  have eq (A : SimpleGraph V) : (E A).card = Shore.d A U := by
    rw [Shore.d,Gap.cut]
    unfold E
    rw [card_filter,sum_product]
    rfl
  have hs : E J ⊆ E H := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,hj (mem_filter.mp h).2⟩
  have heq : E J = E H := by
    apply eq_of_subset_of_card_le hs
    rw [eq,eq,hu]
    exact hb U a (mem_univ _) ha b (mem_univ _) hb'
  have hm : (a,b) ∈ E J := by
    rw [heq]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_compl.mpr hb'⟩,he⟩
  exact (mem_filter.mp hm).2

theorem thin_site (h : Recorded d C) (hb : Shore.ConnectedOn (Contraction.inside k) univ 2)
    (ht : CanThin (Contraction.inside k) c) :
    ∃ s ∈ skips3 (room (graphInput G,d) (name d C k)),
      Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2 ∧
      (neigh (subGraph d C k s) c).card = 2 ∧
      ∀ x y, (Contraction.inside k).Adj x y → ¬(subGraph d C k s).Adj x y → x = c ∨ y = c := by
  obtain ⟨J,hj,hc,hx,_⟩ := ht.graph hb ((show Subcubic C.packing from C.subcubic).part (fiber k))
  by_cases hd : ∀ y, (Contraction.inside k).Adj c y → J.Adj c y
  · obtain ⟨s,hs,he,_⟩ := region_full h default k k
    have hg : neigh (Contraction.inside k) c = neigh J c := by
      ext y
      rw [mem_neigh,mem_neigh]
      exact ⟨hd _,fun h => hj h⟩
    refine ⟨s,hs,(sub_strong h k s).mpr ?_,?_,?_⟩ <;> rw [he]
    · exact hb
    · rwa [hg]
    exact fun _ _ h hn => (hn h).elim
  push Not at hd
  obtain ⟨y,hy,hy'⟩ := hd
  obtain ⟨i,hi,hi',hxi⟩ := Thin.choose h hj hx
  let s := (i,i,i)
  have hle : J ≤ subGraph d C k s := by
    intro u v ha
    exact (Thin.retained h s (hj ha)).mpr ⟨hi' _ _ ha,hi' _ _ ha,hi' _ _ ha⟩
  have hskip := List.mem_range.mpr (Nat.lt_succ_of_le hi)
  refine ⟨s,Weave.installed hskip hskip hskip,(sub_strong h k s).mpr ?_,?_,?_⟩
  · intro A a _ ha b _ hb'
    apply (hc A a (mem_univ _) ha b (mem_univ _) hb').trans
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    by_cases he : J.Adj u v
    · simp [Shore.m,he,hle he]
    simp [Shore.m,he]
  · rw [← hx]
    congr 1
    ext v
    rw [mem_neigh,mem_neigh]
    refine ⟨fun ha => ?_,fun ha => hle ha⟩
    by_contra hv
    have hg := sub_le h k s ha
    exact ((Thin.retained h s hg).mp ha).1 (hxi v hg hv)
  intro u v huv hn
  have he : Thin.pos d u v = i := by
    by_contra hm
    exact hn ((Thin.retained h s huv).mpr ⟨hm,hm,hm⟩)
  exact (Thin.pos_unique h huv hy (he.trans (hxi y hy hy').symm)).imp And.left And.right

theorem safe_site (h : Recorded d C) (hw : Written d C X w) (r : C.Piece)
    (hy : Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2)
    (hh : ∀ x y, (Contraction.inside k).Adj x y → ¬(subGraph d C k s).Adj x y → x = c ∨ y = c)
    (hs : RedPatch X k p q S) (hn : c ∉ S) :
    ∀ e, X.a e ∈ zone S ∨ X.b e ∈ zone S →
      ((encoding h hw).idx e).val ∉ localDrop (job d C r) w (name d C k) s := by
  intro e he hd
  obtain ⟨ha,hb⟩ := localDrop_inside h hw hd
  let x : ↥(fiber k) := ⟨X.a e,mem_fiber.mpr ha⟩
  let y : ↥(fiber k) := ⟨X.b e,mem_fiber.mpr hb⟩
  have hx : (Contraction.inside k).Adj x y := (X.interior k x.property y.property).1
  have hxy : ¬ (subGraph d C k s).Adj x y :=
    fun h' => (pruned_live h hw r k s x y e (.inl ⟨rfl,rfl⟩)).mpr h' hd
  have hb' := (sub_strong h k s).mp hy
  have hmem : x ∈ S ∨ y ∈ S := he.imp (in_zone x).mp (in_zone y).mp
  rcases hh x y hx hxy with hl|hr
  · have hnx : x ∉ S := by rw [hl];exact hn
    exact hxy (boundary (sub_le h k s) hb' hs.2.2.2.1 (hmem.resolve_left hnx) hnx hx.symm).symm
  have hny : y ∉ S := by rw [hr];exact hn
  exact hxy (boundary (sub_le h k s) hb' hs.2.2.2.1 (hmem.resolve_right hny) hny hx)

end Offer
end Poly.Layout.Physical.Remote
