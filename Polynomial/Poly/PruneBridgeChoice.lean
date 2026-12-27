import Poly.PruneBridgeStrong
import Poly.RedRunOptions

/-! # Selecting at most one edge per requested thin endpoint -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Slots
open Poly.Layout Dispatch Trim Poly.Layout.Physical Poly.Weave
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

namespace Thin
variable {k : C.Piece} {x y u v : ↥(fiber k)}
def key (x y : ↥(fiber k)) :=
  (min x.val.val y.val.val,max x.val.val y.val.val)
noncomputable def pos (d : Record) (x y : ↥(fiber k)) :=
  (room (graphInput G,d) (name d C k)).edges.idxOf (key x y)

theorem key_symm (x y : ↥(fiber k)) : key x y = key y x := by
  simp [key,min_comm,max_comm]

theorem key_mem (h : Recorded d C) (hx : (Contraction.inside k).Adj x y) :
    key x y ∈ (room (graphInput G,d) (name d C k)).edges := by
  have hh : C.packing.Adj x.val y.val := hx
  rcases lt_or_gt_of_ne hh.ne with hl|hl
  · have hw := (in_room h k x.val y.val).mpr ⟨hl,x.property,y.property,hh⟩
    simpa [key,min_eq_left (Fin.lt_def.mp hl).le,max_eq_right (Fin.lt_def.mp hl).le] using hw
  have hw := (in_room h k y.val x.val).mpr ⟨hl,y.property,x.property,hh.symm⟩
  simpa [key,min_eq_right (Fin.lt_def.mp hl).le,max_eq_left (Fin.lt_def.mp hl).le] using hw

theorem pos_unique (h : Recorded d C) (hx : (Contraction.inside k).Adj x y)
    (hu : (Contraction.inside k).Adj u v) (he : pos d x y = pos d u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  let H := room (graphInput G,d) (name d C k)
  have h₁ := List.idxOf_lt_length_of_mem (key_mem h hx)
  have h₂ := List.idxOf_lt_length_of_mem (key_mem h hu)
  have hp : key x y = key u v := by
    have hh := congrArg (fun i => H.edges.getD i (0,0)) he
    simpa only [H,pos,List.getD_eq_getElem _ _ h₁,List.getD_eq_getElem _ _ h₂,
      List.getElem_idxOf h₁,List.getElem_idxOf h₂] using hh
  simp only [key,Prod.mk.injEq] at hp
  simp only [Subtype.ext_iff,Fin.ext_iff]
  omega

theorem retained (h : Recorded d C) (s : Trio) (hx : (Contraction.inside k).Adj x y) :
    (subGraph d C k s).Adj x y ↔
      pos d x y ≠ s.1 ∧ pos d x y ≠ s.2.1 ∧ pos d x y ≠ s.2.2 := by
  let H := room (graphInput G,d) (name d C k)
  have hh : C.packing.Adj x.val y.val := hx
  have he : (subGraph d C k s).Adj x y ↔ key x y ∈ (cut3 H s).edges := by
    rw [sub_adj h k s]
    rcases lt_or_gt_of_ne hh.ne with hl|hl
    · have hn : (y.val.val,x.val.val) ∉ (cut3 H s).edges :=
        fun hm => hl.not_ge ((in_room h k _ _).mp (List.mem_filter.mp hm).1).1.le
      simp only [key,min_eq_left (Fin.lt_def.mp hl).le,max_eq_right (Fin.lt_def.mp hl).le]
      exact or_iff_left hn
    have hn : (x.val.val,y.val.val) ∉ (cut3 H s).edges :=
      fun hm => hl.not_ge ((in_room h k _ _).mp (List.mem_filter.mp hm).1).1.le
    simp only [key,min_eq_right (Fin.lt_def.mp hl).le,max_eq_left (Fin.lt_def.mp hl).le]
    exact or_iff_right hn
  rw [he]
  simp [cut3,H,key_mem h hx,pos,and_assoc]

theorem choose (h : Recorded d C) {J : SimpleGraph ↥(fiber k)}
    (hj : J ≤ Contraction.inside k) (hx : (neigh J x).card = 2) :
    let m := (room (graphInput G,d) (name d C k)).edges.length
    ∃ i ≤ m, (∀ u v, J.Adj u v → pos d u v ≠ i) ∧
      ∀ v, (Contraction.inside k).Adj x v → ¬ J.Adj x v → pos d x v = i := by
  let m := (room (graphInput G,d) (name d C k)).edges.length
  by_cases h₀ : ∀ y, (Contraction.inside k).Adj x y → J.Adj x y
  · exact ⟨m,le_rfl,fun _ _ hh => (List.idxOf_lt_length_of_mem (key_mem h (hj hh))).ne,
      fun _ ha hb => (hb (h₀ _ ha)).elim⟩
  push Not at h₀
  obtain ⟨y,hy,hy'⟩ := h₀
  refine ⟨pos d x y,(List.idxOf_lt_length_of_mem (key_mem h hy)).le,?_,?_⟩
  · intro u v hv he
    rcases pos_unique h hy (hj hv) he.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hy' hv
    exact hy' hv.symm
  intro z hz hz'
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k) x
  have hs : insert y (neigh J x) ⊆ neigh (Contraction.inside k) x :=
    insert_subset (mem_neigh.mpr hy) (fun _ hh => mem_neigh.mpr (hj (mem_neigh.mp hh)))
  have he : insert y (neigh J x) = neigh (Contraction.inside k) x := by
    apply eq_of_subset_of_card_le hs
    rw [card_insert_of_notMem (mt mem_neigh.mp hy'),hx]
    exact hd
  have hm : z ∈ insert y (neigh J x) := by rw [he];exact mem_neigh.mpr hz
  rw [(mem_insert.mp hm).resolve_right (mt mem_neigh.mp hz')]

end Thin
end Poly.Layout.Physical.Remote
