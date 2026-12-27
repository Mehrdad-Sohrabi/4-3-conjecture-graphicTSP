import Poly.QuietRank
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.PolyTime Finset Gap Gap.Source
open Poly.Layout Poly.Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {I : V → ℕ} {J : SimpleGraph V}
  {R : Rows} {vs : List ℕ} {p q c : V} {U : Finset V} {N : ℕ}

def clusterName (I : V → ℕ) (U : Finset V) (p : V) : Option ↥U → ℕ
  | none => I p
  | some x => I x.val

theorem clusterName_inj (h : Read I vs R J) (hs : Slice J p q U) :
    Function.Injective (clusterName I U p) := by
  rintro (_|a) (_|b) he
  · rfl
  · exact ((hs.inside _ b.property).1 (h.inj he).symm).elim
  · exact ((hs.inside _ a.property).1 (h.inj he)).elim
  exact congrArg some (Subtype.ext (h.inj he))

theorem cluster_name (h : Read I vs R J) (hs : Slice J p q U) (hc : c ∈ U) (x : V) :
    clusterNode (cluster R vs (I p) (I q) (I c)) (I p) (I x) =
      clusterName I U p (Slice.collapse U x) := by
  by_cases hx : x ∈ U <;>
    simp [clusterNode,cluster_mem h hs hc,Slice.collapse,hx,clusterName]

theorem cluster_verts (h : Read I vs R J) (hb : ∀ i, I i < N)
    (hs : Slice J p q U) (hc : c ∈ U) (i : ℕ) :
    i ∈ (clusterTask N R vs (I p) (I q) (I c)).2 ↔ ∃ v, clusterName I U p v = i := by
  simp only [clusterTask,List.mem_cons,List.mem_filter,List.mem_range,List.contains_iff_mem]
  constructor
  · rintro (rfl|⟨_,hi⟩)
    · exact ⟨none,rfl⟩
    have hv : i ∈ vs := (List.mem_filter.mp (List.mem_filter.mp (component_sub hi)).1).1
    obtain ⟨x,rfl⟩ := (h.names _).mp hv
    exact ⟨some ⟨x,(cluster_mem h hs hc _).mp hi⟩,rfl⟩
  rintro ⟨(_|x),rfl⟩
  · exact .inl rfl
  exact .inr ⟨hb _,(cluster_mem h hs hc _).mpr x.property⟩

theorem cluster_read (h : Read I vs R J) (hb : ∀ i, I i < N)
    (hs : Slice J p q U) (hc : c ∈ U) :
    let t := clusterTask N R vs (I p) (I q) (I c)
    Read (clusterName I U p) t.2 t.1.1 (Slice.graph J U) := by
  have hinj := clusterName_inj h hs
  have bound (x : Option ↥U) : clusterName I U p x < N := by
    cases x <;> exact hb _
  refine ⟨hinj,cluster_verts h hb hs hc,?_⟩
  intro u v
  let i := (⟨_,bound u⟩ : Fin N)
  simp only [clusterTask,clusterRows]
  rw [row_range _ i,List.mem_filter,and_iff_right (List.mem_range.mpr (bound v))]
  simp only [Bool.and_eq_true,bne_iff_ne,List.any_eq_true,List.contains_iff_mem,beq_iff_eq]
  constructor
  · rintro ⟨hne,x,hx,y,hy,⟨he,h₁⟩,h₂⟩
    obtain ⟨a,rfl⟩ := (h.names _).mp hx
    obtain ⟨b,rfl⟩ := (h.names _).mp hy
    rw [cluster_name h hs hc] at h₁ h₂
    exact ⟨mt (congrArg (clusterName I U p)) hne,a,b,(h.adj _ _).mp he,hinj h₁,hinj h₂⟩
  rintro ⟨hne,a,b,he,h₁,h₂⟩
  exact ⟨hinj.ne hne,_,h.named a,_,h.named b,⟨(h.adj _ _).mpr he,
    (cluster_name h hs hc _).trans (congrArg _ h₁)⟩,
    (cluster_name h hs hc _).trans (congrArg _ h₂)⟩

theorem cluster_connected (hj : TwoConnected J) (hne : p ≠ q)
    (hs : Slice J p q U) (hc : c ∈ U) : (Slice.graph J U).Connected := by
  obtain ⟨i,hi⟩ := hs.attached hj hne ⟨c,hc⟩
  obtain ⟨he,hi⟩ := mem_inter.mp hi
  have ht : (Slice.graph J U).Adj none (Slice.collapse U i) :=
    ⟨Ne.symm (fun h => Slice.nil.mp h hi),p,i,Slots.mem_neigh.mp he,
      Slice.nil.mpr (fun hp => (hs.inside _ hp).1 rfl),rfl⟩
  have reach (x : Option ↥U) : (Slice.graph J U).Reachable none x := by
    cases x with
    | none => exact SimpleGraph.Reachable.rfl
    | some x =>
      suffices (Slice.graph J U).Reachable none (Slice.collapse U x.val) by
        simpa [Slice.collapse,x.property]
      apply (hs.connected (fun z => (Slice.graph J U).Reachable none (Slice.collapse U z)) ?_
        i hi x.val x.property).mp ht.reachable
      intro a ha b _ hab
      have h : (Slice.graph J U).Adj (Slice.collapse U a) (Slice.collapse U b) :=
        ⟨fun h => hab.ne (Slice.unique ha h),a,b,hab,rfl,rfl⟩
      exact ⟨fun hr => hr.trans h.reachable,fun hr => hr.trans h.symm.reachable⟩
  refine ⟨?_⟩
  intro x y
  exact (reach x).symm.trans (reach y)

end Poly.Layout.Physical.Remote
