import Poly.RedRunComplete

/-! # Three deleted edges suffice to preserve two sources and a constrained middle vertex -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {p q c x : ↥(fiber k)} {s : Weave.Trio}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay Gap.Source Gap.Slots Gap.Shore


theorem split_skip (h : Recorded d C) {J : SimpleGraph ↥(fiber k)}
    (hj : J ≤ Contraction.inside k) (hc : ConnectedOn J univ 2)
    (hx : (neigh J c).card = 2) (hy : (neigh J x).card = 2) (hneq : c ≠ q) :
    ∃ s ∈ skips3 (room (graphInput G,d) (name d C k)),
      Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2 ∧
      J ≤ subGraph d C k s ∧ (neigh (subGraph d C k s) c).card = 2 ∧
      (neigh (subGraph d C k s) x).card = 2 ∧ neigh (subGraph d C k s) q = neigh J q := by
  let m := (room (graphInput G,d) (name d C k)).edges.length
  obtain ⟨i,hi,hi',hxi⟩ := Thin.choose h hj hx
  obtain ⟨j,hj',hj'',hyj⟩ := Thin.choose h hj hy
  have hz : ∃ z ≤ m, (∀ u v, J.Adj u v → Thin.pos d u v ≠ z) ∧
      ∀ v, (Contraction.inside k).Adj q v → ¬ J.Adj q v → Thin.pos d q v = z := by
    by_cases h₂ : (neigh J q).card = 2
    · exact Thin.choose h hj h₂
    refine ⟨m,le_rfl,fun _ _ hh => (List.idxOf_lt_length_of_mem (Thin.key_mem h (hj hh))).ne,?_⟩
    intro i hi hi'
    have hsub : neigh J q ⊂ neigh (Contraction.inside k) q :=
      ⟨fun _ h₁ => mem_neigh.mpr (hj (mem_neigh.mp h₁)),
        fun h => hi' (mem_neigh.mp (h (mem_neigh.mpr hi)))⟩
    have h₃ := card_lt_card hsub
    have hb : (neigh (Contraction.inside k) q).card ≤ 3 :=
      (show Subcubic C.packing from C.subcubic).part (fiber k) q
    have hl := hc {q} q (mem_univ _) (mem_singleton_self _) c (mem_univ _)
      (mt mem_singleton.mp hneq)
    rw [Shore.singleton] at hl
    omega
  obtain ⟨z,hz,hz',haz⟩ := hz
  let s := (i,j,z)
  have hle : J ≤ subGraph d C k s := by
    intro u v ha
    exact (Thin.retained h s (hj ha)).mpr ⟨hi' _ _ ha,hj'' _ _ ha,hz' _ _ ha⟩
  refine ⟨s,Weave.installed (List.mem_range.mpr (Nat.lt_succ_of_le hi))
    (List.mem_range.mpr (Nat.lt_succ_of_le hj')) (List.mem_range.mpr (Nat.lt_succ_of_le hz)),
    (sub_strong h k s).mpr ?_,hle,?_,?_,?_⟩

  · intro A a _ ha b _ hb
    apply (hc A a (mem_univ _) ha b (mem_univ _) hb).trans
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
  · rw [← hy]
    congr 1
    ext v
    rw [mem_neigh,mem_neigh]
    refine ⟨fun ha => ?_,fun ha => hle ha⟩
    by_contra hv
    have hg := sub_le h k s ha
    exact ((Thin.retained h s hg).mp ha).2.1 (hyj v hg hv)
  
  ext v
  rw [mem_neigh,mem_neigh]
  refine ⟨fun ha => ?_,fun ha => hle ha⟩
  by_contra hv
  have hg := sub_le h k s ha
  exact ((Thin.retained h s hg).mp ha).2.2 (haz v hg hv)

end Poly.Layout.Physical.Remote
