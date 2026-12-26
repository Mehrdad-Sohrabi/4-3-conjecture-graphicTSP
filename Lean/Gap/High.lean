import Gap.Ring
import Gap.Initial

/-! # Simultaneous elimination of all rings containing high vertices

Choose the alternating change once for the set of eligible vertices in
each component. The sign at the chosen vertex removes one unit of degree.
Other rows are preserved. The choices agree at both ends of every edge.
-/
noncomputable section
namespace Gap
open Finset Slots
open scoped Classical

variable {V : Type} [Fintype V] {x z : V → V → ℝ} {F : SimpleGraph V}

structure Change (x : V → V → ℝ) (F : SimpleGraph V) (d : V → V → ℝ) : Prop where
  symm : ∀ i j, d i j = d j i
  supp : ∀ i j, ¬ F.Adj i j → d i j = 0
  entries : ∀ i j, d i j = 0 ∨ d i j = 1/2 ∨ d i j = -(1/2)
  degrees : ∀ i, deg d i = 0 ∨ deg d i = -1 ∧ 3 ≤ deg x i ∧ (neigh F i).Nonempty
  active : ∀ i j, F.Adj i j → (d i j = 0 ↔ ∀ w, F.Reachable i w → deg x w < 3)

theorem simultaneous (hF : Ring.Cycles F) (hr : Rigid F) (x : V → V → ℝ) :
    ∃ d, Change x F d := by
  let pool (v : V) := univ.filter fun w =>
    F.Reachable v w ∧ 3 ≤ deg x w ∧ (neigh F w).Nonempty
  have mem (i w : V) : w ∈ pool i ↔
      F.Reachable i w ∧ 3 ≤ deg x w ∧ (neigh F w).Nonempty := by simp [pool]
  have pick (S : Finset V) : ∃ D : V → V → ℝ,
      D = 0 ∧ (∀ v, S ≠ pool v ∨ S = ∅) ∨ ∃ w ∈ S, Ring.Elimination F w D := by
    by_cases h : ∃ v, S = pool v ∧ S.Nonempty
    · obtain ⟨v,rfl,w,hw⟩ := h
      obtain ⟨D,hD⟩ := Ring.exists_elimination hF hr ((mem v w).mp hw).2.2
      exact ⟨D,Or.inr ⟨w,hw,hD⟩⟩
    · refine ⟨0,Or.inl ⟨rfl,fun v => or_iff_not_imp_left.mpr ?_⟩⟩
      intro h'
      exact by_contra fun hn => h ⟨v,not_not.mp h',ne_empty_iff_nonempty.mp hn⟩
  choose D hd using pick
  let d (i j : V) := D (pool i) i j
  have zero (i j : V) (h : ¬ F.Adj i j) : d i j = 0 := by
    rcases hd (pool i) with ⟨he,_⟩ | ⟨w,_,he⟩
    · simp [d, he]
    · exact he.supp _ _ h
  have same {i j : V} (h : F.Reachable i j) : pool i = pool j := by
    ext w
    rw [mem,mem]
    exact and_congr ⟨h.symm.trans, h.trans⟩ Iff.rfl
  refine ⟨d,?_,zero,?_,?_,?_⟩
  · intro i j
    by_cases h : F.Adj i j
    · unfold d
      rw [← same h.reachable]
      rcases hd (pool i) with ⟨he,_⟩ | ⟨w,_,he⟩
      · simp [he]
      · exact he.symm i j
    · rw [zero _ _ h, zero _ _ (fun h' => h h'.symm)]
  · intro i j
    rcases hd (pool i) with ⟨he,_⟩ | ⟨w,_,he⟩
    · exact Or.inl (by simp [d,he])
    · exact he.entries i j
  · intro i
    change deg (D (pool i)) i = 0 ∨ deg (D (pool i)) i = -1 ∧ _
    rcases hd (pool i) with ⟨he,_⟩ | ⟨w,hw,he⟩
    · simp [deg,he]
    · by_cases hi : i = w
      · subst w
        exact Or.inr ⟨he.root,((mem _ _).mp hw).2⟩
      · exact Or.inl (he.others i hi)
  · intro i j hij
    rcases hd (pool i) with ⟨he,hp⟩ | ⟨w,hw,he⟩
    · refine ⟨fun _ k hik => ?_, fun _ => by simp [d,he]⟩
      have hk : (neigh F k).Nonempty := by
        rw [SimpleGraph.reachable_iff_reflTransGen] at hik
        cases hik with
        | refl => exact ⟨j,mem_neigh.mpr hij⟩
        | tail _ ha => exact ⟨_,mem_neigh.mpr ha.symm⟩
      by_contra! hh
      have h := (mem i k).mpr ⟨hik,hh,hk⟩
      rw [(hp i).resolve_left (not_not.mpr rfl)] at h
      exact notMem_empty _ h
    · have hw' := (mem i w).mp hw
      have hn := (he.support_iff hr i j).mpr ⟨hij,hw'.1.symm⟩
      exact ⟨fun h => (hn h).elim, fun h => ((h w hw'.1).not_ge hw'.2.1).elim⟩

namespace Change
variable {d : V → V → ℝ}

theorem untouched (hd : Change x F d) {i j : V} (h : F.Adj i j) (he : d i j = 0) :
    ∀ k, d i k = 0 := by
  intro k
  by_cases hk : F.Adj i k
  · exact (hd.active _ _ hk).mpr ((hd.active _ _ h).mp he)
  · exact hd.supp _ _ hk

def rest (F : SimpleGraph V) (d : V → V → ℝ) (hd : Change x F d) : SimpleGraph V where
  Adj i j := F.Adj i j ∧ d i j = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm,(hd.symm _ _).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem remaining {G : SimpleGraph V} (hd : Change x F d) (hF : Rings G F) :
    Rings G (rest F d hd) := by
  refine ⟨fun _ _ hij => hF.host hij.1,?_,?_⟩
  · intro i
    by_cases h : (neigh (rest F d hd) i).Nonempty
    · obtain ⟨j,hj⟩ := h
      have hh := mem_neigh.mp hj
      have he : neigh (rest F d hd) i = neigh F i := by
        ext k
        simp [rest,hd.untouched hh.1 hh.2 k]
      rw [he]
      exact hF.degrees i
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))
  · intro m hm hs he
    exact hF.rigid m hm (fun i j hij => hs i j fun h => hij h.1) he

end Change
end Gap
