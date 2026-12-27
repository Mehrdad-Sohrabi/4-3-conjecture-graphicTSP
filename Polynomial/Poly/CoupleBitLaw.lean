import Poly.CoupleStackBits
import Poly.CoupleBoundary

/-!
# Semantic guarantee of the bit-vector machine

Under the child edge laws, equality of the complete interface
distribution follows from the cut type. The output gather may copy,
reorder or drop positions. Every retained position keeps probability
two thirds, including repeated copies of a crossing flag.
-/
namespace Poly.Coupling.Stack.Bits
open Machine Poly.Splits

def bit (i : ℕ) (x : Vector) := x.getD i false

structure BitLaw (p : Law Vector) (n : ℕ) : Prop where
  valid : Valid p
  width : ∀ z ∈ p.cells, z.value.length = n
  marg : ∀ i < n, p.prob (bit i) true = 2/3

variable {p q : Law Vector} {j : Code} {n m : ℕ}

def balanced (j : Code) (p q : Law Vector) :=
  Same (op j).left (op j).right p q

theorem coarsen {σ : Type} [DecidableEq σ] {left right : Vector → σ}
    (hp : Valid p) (hq : Valid q) (h : Certificate left right p q)
    (f : σ → Vector) (hl : ∀ x ∈ p.cells, read j.1.2 x.value = f (left x.value))
    (hr : ∀ y ∈ q.cells, read j.2 y.value = f (right y.value)) :
    balanced j p q := by
  apply (same_iff_prob hp hq).mpr
  intro s
  rw [Law.prob_mean,Law.prob_mean,← h.mean_fst,← h.mean_snd]
  refine Law.mean_congr _ fun z hz => ?_
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩,he⟩ := h.compatible z hz
  have hL := hl x hx
  have hR := hr y hy
  rw [hx',he] at hL
  rw [hy'] at hR
  simp only [op,key,hL,hR]

theorem disjoint (hp : BitLaw p n) (hq : BitLaw q m)
    (hl : j.1.2 = []) (hr : j.2 = []) :
    balanced j p q :=
  coarsen hp.valid hq.valid (disjoint_law hp.valid hq.valid) (fun _ => [])
    (by simp [read,hl]) (by simp [read,hr])

theorem two (hp : BitLaw p n) (hq : BitLaw q m)
    (i k : ℕ) (hi : i < n) (hk : k < m) (hl : j.1.2 = [i]) (hr : j.2 = [k]) :
    balanced j p q :=
  coarsen hp.valid hq.valid
    (two_cut_law hp.valid hq.valid ((hp.marg i hi).trans (hq.marg k hk).symm))
    (fun b => [b]) (by simp [read,hl,bit]) (by simp [read,hr,bit])

def pairBits (i : Fin 3) := List.ofFn (fun k : Fin 3 => decide (i ≠ k))

/-- Each listed hub has exactly two selected spokes on every row. -/
structure Hub (p : Law Vector) (n : ℕ) (indices : List ℕ) (omitEdge : Vector → Fin 3) : Prop where
  shape : ∃ I : Fin 3 → ℕ, indices = List.ofFn I ∧ ∀ i, I i < n
  selected : ∀ z ∈ p.cells, read indices z.value = pairBits (omitEdge z.value)

theorem Hub.prob {is : List ℕ} {left : Vector → Fin 3}
    (h : Hub p n is left) (hp : BitLaw p n) (i : Fin 3) :
    p.prob (spoke left i) true = 2/3 := by
  obtain ⟨I,he,hi⟩ := h.shape
  rw [← hp.marg (I i) (hi i),Law.prob_mean,Law.prob_mean]
  refine Law.mean_congr _ fun z hz => ?_
  have he' := h.selected z hz
  have hx := congrArg (fun l : List Bool => l[i.val]?) he'
  simp only [he,read,pairBits,List.getElem?_map,List.getElem?_ofFn,dite_eq_left i.isLt,
    Option.map_some,Option.some.injEq,Fin.eta] at hx
  simp only [bit,spoke,hx,decide_eq_true_eq]

theorem three {left right : Vector → Fin 3} (hp : BitLaw p n) (hq : BitLaw q m)
    (hl : Hub p n j.1.2 left) (hr : Hub q m j.2 right) :
    balanced j p q :=
  coarsen hp.valid hq.valid (three_cut_law hp.valid hq.valid (hl.prob hp) (hr.prob hq))
    pairBits hl.selected hr.selected

theorem joint_marginal (hp : BitLaw p n) (hq : BitLaw q m)
    (h : balanced j p q) {k : ℕ} (hk : k < n+m) :
    (couple (op j).left (op j).right p q).prob (fun z => bit k (z.1 ++ z.2)) true = 2/3 := by
  have hc := correct hp.valid hq.valid h
  by_cases hl : k < n
  · rw [← hp.marg k hl,Law.prob_mean,Law.prob_mean,← hc.mean_fst]
    refine Law.mean_congr _ fun z hz => ?_
    obtain ⟨x,hx,hx'⟩ := (hc.compatible z hz).1
    have hk' : k < z.value.1.length := by rw [← hx',hp.width _ hx]; exact hl
    simp only [bit,List.getD_eq_getElem?_getD,List.getElem?_append_left hk']
  rw [← hq.marg (k-n) (by omega),Law.prob_mean,Law.prob_mean,← hc.mean_snd]
  refine Law.mean_congr _ fun z hz => ?_
  obtain ⟨x,hx,hx'⟩ := (hc.compatible z hz).1
  have hk' : z.value.1.length = n := by rw [← hx',hp.width _ hx]
  simp only [bit,List.getD_eq_getElem?_getD,List.getElem?_append_right (show z.value.1.length ≤ k by omega),hk']

theorem merge_law (hp : BitLaw p n) (hq : BitLaw q m) (h : balanced j p q)
    (hi : ∀ k ∈ j.1.1, k < n + m) :
    BitLaw (merge (op j) p q) j.1.1.length := by
  have hc := correct hp.valid hq.valid h
  refine ⟨hc.valid.map _,?_,?_⟩
  · intro z hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    simp [op,read]
  intro i hi'
  have hindex := hi j.1.1[i] (List.getElem_mem hi')
  rw [← joint_marginal hp hq h hindex,merge,Law.prob_mean,Law.mean_map,Law.prob_mean]
  refine Law.mean_congr _ fun z _ => ?_
  have he (x : Vector) : bit i (read j.1.1 x) = bit j.1.1[i] x := by
    unfold bit read
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi']
    rfl
  simp only [op,he]

end Poly.Coupling.Stack.Bits
