import Poly.RedRunStage
import Poly.RedRunStageOrder
import Gap.SourceLeaf

/-! # A one-sided leaf is automatically entirely before its ordinary exit -/
namespace Poly.Layout.Physical.Remote
open Poly.Layout Poly.Trim Gap Gap.Source Gap.Slots Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {I : V → ℕ} {J : SimpleGraph V}
  {R : Rows} {vs : List ℕ} {p q c x : V} {U Y : Finset V} {N : ℕ}


theorem stage_leaf (h : Read I vs R J) (N : ℕ) (hj : TwoConnected J)
    (hconn : J.Connected) (hn : c ≠ p) (hqp : q ≠ p)
    (b : Leaf J q c x Y) (hp : p ∉ Y) :
    let f := fun i => Mandate.Staged.score N R vs (I p) (I q) (I c) (I q) (I i)
    StageOrder J p q c c f ∧ (∀ i ∈ Y, f q < f i) ∧
      (∀ i, J.Adj q i → i ∉ Y → f i < f q) ∧ f x < f c := by
  let t : Bipolar.Task := ((R,I p,I c),vs)
  have fit : Bipolar.Fits I J p c t := ⟨h,rfl,rfl,hn.symm,hj,hconn⟩
  let g (i : V) := Bipolar.rank t (I i)
  intro f
  have heq : f = g := by funext i; simp [f,g,t,Mandate.Staged.score]
  rw [heq]
  have high (i : V) (hi : i ≠ c) : g i < g c := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ g ⟨c,mem_univ _⟩
    have he : j = c := by
      by_contra h
      obtain ⟨k,_,hk⟩ := fit.following h
      exact hk.not_ge (hj _ (mem_univ _))
    subst j
    exact lt_of_le_of_ne (hj _ (mem_univ _)) (fit.inj.ne hi)
  have above (i : V) (hi : i ∈ Y) : g q < g i := by
    obtain ⟨j,hj,hb⟩ := exists_min_image Y g ⟨i,hi⟩
    obtain ⟨k,hk,hl⟩ := fit.previous (ne_of_mem_of_not_mem hj hp)
    have hk' : k ∉ Y := fun h => hl.not_ge (hb k h)
    have hqk : k = q := by
      by_contra h
      have hkc := (b.only _ hk' h _ hj hk.symm).1
      subst k
      exact hl.not_ge (high _ (ne_of_mem_of_not_mem hj b.before)).le
    subst k
    exact lt_of_lt_of_le hl (hb _ hi)
  have below (i) (hi : J.Adj q i) (he : g i < g q) : i ∈ neigh J q \ Y :=
    mem_sdiff.mpr ⟨mem_neigh.mpr hi,fun hy => he.not_ge (above i hy).le⟩
  refine ⟨⟨fit.inj,?_,fun _ h _ => fit.previous h,
    fun _ _ _ h _ => fit.following h,?_⟩,above,?_,high _ b.head.ne.symm⟩
  · intro i hi
    have h₀ : g p = 0 := (fit.zero p).mpr rfl
    rw [h₀]
    exact Nat.pos_of_ne_zero (mt (fit.zero i).mp hi)
  · intro i j hi hj h₁ h₂
    exact card_le_one.mp b.remaining.le _ (below i hi h₁) _ (below j hj h₂)
  intro i hi hiy
  obtain ⟨j,hj,hl⟩ := fit.previous hqp
  have he : i = j := card_le_one.mp b.remaining.le _ (mem_sdiff.mpr ⟨mem_neigh.mpr hi,hiy⟩)
    _ (below _ hj hl)
  exact he.symm ▸ hl

end Poly.Layout.Physical.Remote
