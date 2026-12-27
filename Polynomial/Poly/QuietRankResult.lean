import Poly.QuietRankRead

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.PolyTime Finset Gap Gap.Source
open Poly.Layout Poly.Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {I : V → ℕ} {J : SimpleGraph V}
  {R : Rows} {vs : List ℕ} {p q c : V} {U : Finset V} {N : ℕ}

theorem cluster_spec (h : Read I vs R J) (hb : ∀ i, I i < N) (hj : TwoConnected J)
    (hne : p ≠ q) (hs : Slice J p q U) (hc : c ∈ U) :
    let f := fun i => clusterRank N R vs (I p) (I q) (I c) (I i)
    (∀ i, f i ≤ N + 1) ∧
    (∀ i ∈ U, ∀ j ∈ U, f i = f j → i = j) ∧
    (∀ i ∈ U, ∃ j, J.Adj i j ∧ (j ∈ U ∧ f j < f i ∨ j=p ∨ j=q)) ∧
    (∀ i ∈ U, i ≠ c → ∃ j ∈ U, J.Adj i j ∧ f i < f j) := by
  intro f
  let t := clusterTask N R vs (I p) (I q) (I c)
  let B := clusterName I U p
  let g := fun x => Bipolar.rank t (B x)
  have fit : Bipolar.Fits B (Slice.graph J U) none (some ⟨c,hc⟩) t :=
    ⟨cluster_read h hb hs hc,rfl,rfl,by simp,hs.quotient hj,cluster_connected hj hne hs hc⟩
  have hl : t.2.length ≤ N + 1 := by
    simp only [t,clusterTask,List.length_cons]
    exact Nat.succ_le_succ ((List.length_filter_le _ _).trans_eq List.length_range)
  have eq (i : V) (hi : i ∈ U) : f i = g (Slice.collapse U i) := by
    have hh : g (some ⟨i,hi⟩) ≤ N + 1 :=
      ((fit.numbered _ _).mp (fit.complete _)).trans hl
    rw [Slice.collapse,dif_pos hi]
    exact min_eq_right hh
  have base : g none = 0 := (fit.zero _).mpr rfl
  refine ⟨fun _ => min_le_left _ _,?_,?_,?_⟩
  · intro i hi j hj he
    rw [eq i hi,eq j hj] at he
    exact Slice.unique hi (fit.inj he)
  · intro i hi
    obtain ⟨_,⟨_,a,b,he,ha,hb'⟩,hlt⟩ := fit.previous (x:=Slice.collapse U i)
      (fun hh => Slice.nil.mp hh hi)
    have hia := Slice.unique hi ha.symm
    subst a
    refine ⟨b,he,?_⟩
    by_cases hb : b ∈ U
    · refine .inl ⟨hb,?_⟩
      rw [eq _ hb,eq _ hi,hb']
      exact hlt
    by_cases hp : b = p
    · exact .inr (.inl hp)
    exact .inr (.inr (by_contra fun hq => hb (hs.closed i hi b ⟨hp,hq⟩ he)))
  intro i hi hne'
  have hnc : Slice.collapse U i ≠ some ⟨c,hc⟩ := by
    intro he
    apply hne'
    exact Slice.unique hi (he.trans (by simp [Slice.collapse,hc]))
  obtain ⟨_,⟨_,a,b,he,ha,hb'⟩,hlt⟩ := fit.following hnc
  have hia := Slice.unique hi ha.symm
  subst a
  have hm : b ∈ U := by
    by_contra hbad
    rw [← hb',Slice.nil.mpr hbad] at hlt
    exact (Nat.not_lt_zero _) (lt_of_lt_of_eq hlt base)
  refine ⟨b,hm,he,?_⟩
  rw [eq _ hi,eq _ hm,hb']
  exact hlt

end Poly.Layout.Physical.Remote
