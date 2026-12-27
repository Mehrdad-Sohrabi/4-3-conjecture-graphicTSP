import Poly.BipolarResult
import Poly.LayoutBlock
import Gap.SourceSliceCuts

/-! Numbering an interior component while treating its entire exterior as one sink. -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.PolyTime Finset Gap Gap.Source
open Poly.Layout Poly.Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {I : V → ℕ} {J : SimpleGraph V}
  {R : Rows} {vs : List ℕ} {p q c : V} {U : Finset V} {N : ℕ}

def cluster (R : Rows) (vs : List ℕ) (p q c : ℕ) : List ℕ :=
  component R (avoid (avoid vs p) q) c

def clusterNode (u : List ℕ) (p i : ℕ) := if u.contains i then i else p

def clusterRows (N : ℕ) (R : Rows) (vs u : List ℕ) (p : ℕ) : Rows :=
  (List.range N).map fun i => (List.range N).filter fun j =>
    i != j && (vs.any fun x => vs.any fun y =>
      (row R x).contains y && clusterNode u p x == i && clusterNode u p y == j)

def clusterTask (N : ℕ) (R : Rows) (vs : List ℕ) (p q c : ℕ) : Bipolar.Task :=
  let u := cluster R vs p q c
  ((clusterRows N R vs u p,p,c),p :: (List.range N).filter u.contains)

def clusterRank (N : ℕ) (R : Rows) (vs : List ℕ) (p q c i : ℕ) : ℕ :=
  min (N+1) (Bipolar.rank (clusterTask N R vs p q c) i)

section
variable {α : Type} {e : α ↪ List Bool} {A : α → Rows} {G U : α → List ℕ}
    {n a b c w : α → ℕ}

@[fun_prop] theorem cluster_time (hr : ComputableInPolyTime A e ER)
    (hv : ComputableInPolyTime G e EL) (hp : ComputableInPolyTime a e encUnary)
    (hq : ComputableInPolyTime b e encUnary) (hc : ComputableInPolyTime c e encUnary) :
    ComputableInPolyTime (fun x => cluster (A x) (G x) (a x) (b x) (c x)) e EL := by
  unfold cluster
  fun_prop

@[fun_prop] theorem clusterRows_time (hn : ComputableInPolyTime n e encUnary)
    (hr : ComputableInPolyTime A e ER) (hv : ComputableInPolyTime G e EL)
    (hu : ComputableInPolyTime U e EL) (hp : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => clusterRows (n x) (A x) (G x) (U x) (a x)) e ER := by
  unfold clusterRows clusterNode
  fun_prop

@[fun_prop] theorem clusterTask_time (hn : ComputableInPolyTime n e encUnary)
    (hr : ComputableInPolyTime A e ER) (hv : ComputableInPolyTime G e EL)
    (hp : ComputableInPolyTime a e encUnary)
    (hq : ComputableInPolyTime b e encUnary) (hc : ComputableInPolyTime c e encUnary) :
    ComputableInPolyTime (fun x => clusterTask (n x) (A x) (G x) (a x) (b x) (c x)) e Bipolar.ED := by
  unfold clusterTask Bipolar.ED Bipolar.EB
  fun_prop

@[fun_prop] theorem clusterRank_time (hn : ComputableInPolyTime n e encUnary)
    (hr : ComputableInPolyTime A e ER) (hv : ComputableInPolyTime G e EL)
    (hp : ComputableInPolyTime a e encUnary) (hq : ComputableInPolyTime b e encUnary)
    (hc : ComputableInPolyTime c e encUnary) (hw : ComputableInPolyTime w e encUnary) :
    ComputableInPolyTime (fun x => clusterRank (n x) (A x) (G x) (a x) (b x) (c x) (w x))
      e encUnary := by
  unfold clusterRank
  fun_prop

end

theorem cluster_mem (h : Read I vs R J) (hs : Slice J p q U) (hc : c ∈ U) (i : V) :
    I i ∈ cluster R vs (I p) (I q) (I c) ↔ i ∈ U := by
  let W := avoid (avoid vs (I p)) (I q)
  have hw : W ⊆ vs := List.Subset.trans List.filter_sublist.subset List.filter_sublist.subset
  have hm (v : V) : I v ∈ W ↔ Inner p q v := by
    simp [W,avoid,h.named,h.inj.ne_iff,Source.Inner,and_comm]
  constructor
  · exact h.propagate hw (fun z => z ∈ U) hc (fun u _ v hv he hu =>
      hs.closed u hu v ((hm _).mp (in_decode.mp hv)) he)
  intro hi
  apply (hs.connected (fun z => I z ∈ component R W (I c)) ?_ c hc i hi).mp
  · exact comp_self ((hm _).mpr (hs.inside _ hc))
  intro u hu v hv he
  exact ⟨h.component_step ((hm _).mpr (hs.inside _ hv)) he,
    h.component_step ((hm _).mpr (hs.inside _ hu)) he.symm⟩

end Poly.Layout.Physical.Remote
