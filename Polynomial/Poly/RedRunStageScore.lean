import Poly.RedRunStage
import Poly.RedRunStageOrder
import Poly.QuietRankResult

/-! # The two interior slices come before the ordinary exit -/
namespace Poly.Layout.Physical.Remote
open Poly.Layout Poly.Trim Gap Gap.Source Gap.Slots Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {I : V → ℕ} {J : SimpleGraph V}
  {R : Rows} {vs : List ℕ} {p q c x : V} {U Y : Finset V} {N : ℕ}


set_option maxHeartbeats 900000 in
theorem stage_slices (h : Read I vs R J) (hb : ∀ i, I i < N) (hj : TwoConnected J)
    (hconn : J.Connected) (hne : p ≠ q)
    (hu : Slice J p q U) (hc : c ∈ U) (hy : Slice J p q Y) (hx : x ∈ Y)
    (hdis : U = Y ∨ Disjoint U Y) (ha : (neigh J q \ (U ∪ Y)).card ≤ 1) :
    StageOrder J p q c x (fun i => Mandate.Staged.score N R vs (I p) (I q) (I c) (I x) (I i)) := by
  let t : Bipolar.Task := ((R,I p,I q),vs)
  have fit : Bipolar.Fits I J p q t := ⟨h,rfl,rfl,hne,hj,hconn⟩
  let f (i : V) := Mandate.Staged.score N R vs (I p) (I q) (I c) (I x) (I i)
  let g (i : V) := Bipolar.rank t (I i)
  let l (i : V) := clusterRank N R vs (I p) (I q) (I c) (I i)
  let r (i : V) := clusterRank N R vs (I p) (I q) (I x) (I i)
  have hlo := cluster_spec h hb hj hne hu hc
  have hro := cluster_spec h hb hj hne hy hx
  have h₀ (i) : g i ≤ vs.length := (fit.numbered _ _).mp (fit.complete i)
  have h₁ (i) : l i ≤ N+1 := hlo.1 i
  have hxp : I x ≠ I q := h.inj.ne (hy.inside _ hx).2
  have heq (i) : f i =
      if i ∈ U then vs.length + 1 + l i else
      if i ∈ Y then vs.length + 1 + (N+2) + r i else g i := by
    simp only [f,Mandate.Staged.score,beq_iff_eq,hxp,ite_false,List.contains_iff_mem,
      cluster_mem h hu hc,cluster_mem h hy hx,t,g,l,r]
  have hpu : p ∉ U := fun h' => (hu.inside _ h').1 rfl
  have hpy : p ∉ Y := fun h' => (hy.inside _ h').1 rfl
  have hqu : q ∉ U := fun h' => (hu.inside _ h').2 rfl
  have hqy : q ∉ Y := fun h' => (hy.inside _ h').2 rfl
  have exterior (i) (hi : i ∉ U) (hi' : i ∉ Y) : f i = g i := by
    simp only [heq,hi,hi',ite_false]
  have hfp : f p = 0 := (exterior _ hpu hpy).trans ((fit.zero _).mpr rfl)
  have hfq : f q ≤ vs.length := (exterior _ hqu hqy).trans_le (h₀ _)
  have big (i) (hi : i ∈ U ∪ Y) : vs.length < f i := by
    rw [heq]
    simp only [mem_union] at hi
    split_ifs <;> first | omega | tauto
  have same (i j) (hi : i ∈ U) (hj : j ∈ U) : f i < f j ↔ l i < l j := by
    simp only [heq,hi,hj,ite_true,add_lt_add_iff_left]
  have notin (i) (hi : i ∈ Y) (hni : i ∉ U) (j) (hj : j ∈ Y) : j ∉ U := by
    rcases hdis with h|h
    · exact (hni (h.symm ▸ hi)).elim
    exact disjoint_right.mp h hj
  have same' (i j) (hi : i ∈ Y) (hni : i ∉ U) (hj : j ∈ Y) :
      f i < f j ↔ r i < r j := by
    simp only [heq,hni,notin i hi hni j hj,hi,hj,ite_false,ite_true,add_lt_add_iff_left]
  have adj (i) (hi : i ∉ U) (hi' : i ∉ Y) (hip : i ≠ p) (hiq : i ≠ q)
      (j) (hj : J.Adj i j) : f j = g j :=
    exterior j (fun h => hi (hu.closed _ h _ ⟨hip,hiq⟩ hj.symm))
      (fun h => hi' (hy.closed _ h _ ⟨hip,hiq⟩ hj.symm))
  change StageOrder J p q c x f
  constructor
  · intro i j hij
    rw [heq,heq] at hij
    have hi := h₀ i
    have hj := h₀ j
    have hi' := h₁ i
    have hj' := h₁ j
    split_ifs at hij <;> try omega
    · exact hlo.2.1 i (by assumption) j (by assumption) (Nat.add_left_cancel hij)
    · exact hro.2.1 i (by assumption) j (by assumption) (Nat.add_left_cancel hij)
    exact fit.inj hij
  · intro i hi
    rw [hfp]
    have : g i ≠ 0 := mt (fit.zero i).mp hi
    rw [heq]
    split_ifs <;> omega
  · intro i hip hiq
    by_cases hi : i ∈ U
    · obtain ⟨j,hj,hl⟩ := hlo.2.2.1 i hi
      refine ⟨j,hj,?_⟩
      have hm := big i (mem_union_left _ hi)
      rcases hl with ⟨hj,hlt⟩|rfl|rfl
      · exact (same j i hj hi).mpr hlt
      · omega
      omega
    by_cases hi' : i ∈ Y
    · obtain ⟨j,hj,hl⟩ := hro.2.2.1 i hi'
      refine ⟨j,hj,?_⟩
      have hm := big i (mem_union_right _ hi')
      rcases hl with ⟨hj,hlt⟩|rfl|rfl
      · exact (same' j i hj (notin _ hi' hi _ hj) hi').mpr hlt
      · omega
      omega
    obtain ⟨j,hj,hlt⟩ := fit.previous hip
    exact ⟨j,hj,by rw [adj i hi hi' hip hiq j hj,exterior i hi hi']; exact hlt⟩
  · intro i hip hiq hic hix
    by_cases hi : i ∈ U
    · obtain ⟨j,hj,ha,hl⟩ := hlo.2.2.2 i hi hic
      exact ⟨j,ha,(same i j hi hj).mpr hl⟩
    by_cases hi' : i ∈ Y
    · obtain ⟨j,hj,ha,hl⟩ := hro.2.2.2 i hi' hix
      exact ⟨j,ha,(same' i j hi' hi hj).mpr hl⟩
    obtain ⟨j,hj,hlt⟩ := fit.following hiq
    exact ⟨j,hj,by rw [adj i hi hi' hip hiq j hj,exterior i hi hi']; exact hlt⟩
  intro i j hi hj hlt hlt'
  exact card_le_one.mp ha _ (mem_sdiff.mpr ⟨mem_neigh.mpr hi,
    fun h => hlt.not_ge (hfq.trans (big _ h).le)⟩) _
    (mem_sdiff.mpr ⟨mem_neigh.mpr hj,fun h => hlt'.not_ge (hfq.trans (big _ h).le)⟩)

end Poly.Layout.Physical.Remote
