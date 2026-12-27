import Poly.PruneBridgeThin
import Poly.DualRunRegion
import Poly.RedRunSinks
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}
open Gap.Source Gap.Slots Gap.Links Gap.Circle.Stem
open Gap.Labelled
variable {p q c : ↥(fiber k)} {s : Trio}

theorem region_up {J H : SimpleGraph ↥(fiber k)} (hr : Region J p q)
    (hle : J ≤ H) (hH : H ≤ Contraction.inside k) : Region H p q := by
  obtain ⟨x,hx,h₁⟩ := hr.left
  obtain ⟨y,hy,h₂⟩ := hr.right
  refine ⟨hr.distinct,Shore.down ((show Subcubic C.packing from C.subcubic).part _) hH,
    fun P h => hr.inside P (fun i j hi hj he => h i j hi hj (hle he)),
    ⟨x,hx,hle h₁⟩,⟨y,hy,hle h₂⟩,?_⟩
  intro S hs hp hq
  refine (hr.cuts S hs hp hq).trans ?_
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  by_cases he : J.Adj u v
  · simp [Shore.m,he,hle he]
  simp [Shore.m,he]

theorem region_skip (h : Recorded d C) {J : SimpleGraph ↥(fiber k)}
    (hj : J ≤ Contraction.inside k) (hr : Region J p q) (hx : (neigh J c).card = 2) :
    ∃ s ∈ skips3 (room (graphInput G,d) (name d C k)), Region (subGraph d C k s) p q ∧
      (neigh (subGraph d C k s) c).card = 2 := by
  let m := (room (graphInput G,d) (name d C k)).edges.length
  obtain ⟨i,hi,hi',hxi⟩ := Thin.choose h hj hx
  let s := (i,m,m)
  have hle : J ≤ subGraph d C k s := by
    intro u v ha
    have hn := (List.idxOf_lt_length_of_mem (Thin.key_mem h (hj ha))).ne
    exact (Thin.retained h s (hj ha)).mpr ⟨hi' _ _ ha,hn,hn⟩
  refine ⟨s,Weave.installed (List.mem_range.mpr (Nat.lt_succ_of_le hi))
    (List.mem_range.mpr (Nat.lt_succ_self m)) (List.mem_range.mpr (Nat.lt_succ_self m)),
    region_up hr hle (sub_le h k s),?_⟩
  rw [← hx]
  congr 1
  ext v
  rw [mem_neigh,mem_neigh]
  refine ⟨fun ha => ?_,fun ha => hle ha⟩
  by_contra hv
  have hg := sub_le h k s ha
  exact ((Thin.retained h s hg).mp ha).1 (hxi v hg hv)

theorem region_full (h : Recorded d C) (w : Solution) (r k : C.Piece) :
    ∃ s ∈ skips3 (room (graphInput G,d) (name d C k)),
      subGraph d C k s = Contraction.inside k ∧ localDrop (job d C r) w (name d C k) s = [] := by
  let H := room (graphInput G,d) (name d C k)
  let m := H.edges.length
  let s := (m,m,m)
  have ht := List.mem_range.mpr (Nat.lt_succ_self m)
  refine ⟨s,Weave.installed ht ht ht,le_antisymm (sub_le h k s) ?_,?_⟩
  · intro x y he
    have hn := (List.idxOf_lt_length_of_mem (Thin.key_mem h he)).ne
    exact (Thin.retained h s he).mpr ⟨hn,hn,hn⟩
  have heq : cut3 H s = H := by
    have hh : (cut3 H s).edges = H.edges := by
      apply List.filter_eq_self.mpr
      intro e he
      simp [s,m,(List.idxOf_lt_length_of_mem he).ne]
    exact congrArg (fun l => (⟨H.verts,l⟩ : MGraph)) hh
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  let e := (graph (job d C r).1 w.1).endsN i
  have hh : (H.edges.contains e && !(cut3 H s).edges.contains e) = true := (List.mem_filter.mp hi).2
  rw [heq] at hh
  simp at hh

end Poly.Layout.Physical.Remote
