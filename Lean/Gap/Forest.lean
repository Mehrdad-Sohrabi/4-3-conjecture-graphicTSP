import Gap.Order
import Gap.Slots
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Extending a prescribed forest to a rooted spanning tree

We use the leaf property of every nonempty induced subgraph as the
forest hypothesis. It implies the usual edge bound on every vertex set.
Grow one tree in each component of the prescribed forest. The edge bound
forces each of these trees to contain every prescribed edge in its
component. Finally attach one whole component at a time using host edges.
-/
noncomputable section
namespace Gap
open Finset Slots
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {F G : SimpleGraph V}
variable {S : Finset V} {r : V} {p : V → V} {d : V → ℕ}

namespace Forest

/-- Every nonempty induced subgraph has an isolated vertex or a leaf. -/
def Acyclic (F : SimpleGraph V) : Prop :=
  ∀ A : Finset V, A.Nonempty → ∃ v ∈ A, ((neigh F v) ∩ A).card ≤ 1

private def adj (F : SimpleGraph V) (i j : V) : ℕ := if F.Adj i j then 1 else 0

omit [Fintype V] [DecidableEq V] in
private theorem adj_symm (F : SimpleGraph V) (i j : V) : adj F i j = adj F j i := by
  simp only [adj,F.adj_comm i j]

/-- Directed incidence count bounded by twice the number of vertices minus two. -/
theorem edge_bound (ha : Acyclic F) (S : Finset V) (hs : S.Nonempty) :
    (∑ i ∈ S, ∑ j ∈ S, if F.Adj i j then 1 else 0) + 2 ≤ 2 * S.card := by
  change (∑ i ∈ S, ∑ j ∈ S, adj F i j) + 2 ≤ 2 * S.card
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨u,hu,hle⟩ := ha S hs
    by_cases h : (S.erase u).Nonempty
    · have hk := ih (S.erase u) (erase_ssubset hu) h
      have hrow : (∑ j ∈ S, adj F u j) ≤ 1 := by
        have he : neigh F u ∩ S = S.filter (fun v => F.Adj u v) := by
          ext; simp [and_comm]
        rwa [he,card_filter] at hle
      have hcol : (∑ i ∈ S.erase u, adj F i u) ≤ 1 := by
        simp_rw [fun i => adj_symm F i u]
        exact le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset u S)
          (fun _ _ _ => Nat.zero_le _)) hrow
      have hrest : (∑ i ∈ S.erase u, ∑ j ∈ S, adj F i j) =
          (∑ i ∈ S.erase u, ∑ j ∈ S.erase u, adj F i j) +
            ∑ i ∈ S.erase u, adj F i u := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => (sum_erase_add S (adj F i) hu).symm
      rw [← sum_erase_add S _ hu, hrest]
      rw [card_erase_of_mem hu] at hk
      have := card_pos.mpr hs
      omega
    · have hem := not_nonempty_iff_eq_empty.mp h
      have he : S = {u} := by rw [← insert_erase hu, hem, insert_empty_eq]
      simp [he,adj]

/-- A rooted tree on S. The depth need only decrease along parent links. -/
structure Branch (G : SimpleGraph V) (S : Finset V) (r : V) (p : V → V) (d : V → ℕ) : Prop where
  root : r ∈ S
  fixed : p r = r
  parent : ∀ i ∈ S, i ≠ r → p i ∈ S
  lower : ∀ i ∈ S, i ≠ r → d (p i) < d i
  edge : ∀ i ∈ S, i ≠ r → G.Adj i (p i)

/-- All prescribed edges inside a rooted tree in F must already be parent links. -/
theorem Branch.exhausts (h : Branch F S r p d) (ha : Acyclic F)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : F.Adj u v) : p u = v ∨ p v = u := by
  let b (i j : V) : ℕ := if i = r then 0 else if j = p i then 1 else 0
  have count : (∑ i ∈ S, ∑ j ∈ S, b i j) + 1 = S.card := by
    have row (i : V) (hi : i ∈ S.erase r) : (∑ j ∈ S, b i j) = 1 := by
      obtain ⟨hr,hm⟩ := mem_erase.mp hi
      simp [b,hr,h.parent i hm hr]
    rw [← sum_erase_add S _ h.root, sum_congr (s₂ := S.erase r) rfl row]
    simp [b,card_erase_of_mem h.root]
    have := card_pos.mpr (show S.Nonempty from ⟨r,h.root⟩)
    omega
  have hle (i) (hi : i ∈ S) (j) (hj : j ∈ S) : b i j + b j i ≤ adj F i j := by
    have he₁ : i ≠ r → j = p i → F.Adj i j :=
      fun hr he => he.symm ▸ h.edge _ hi hr
    have he₂ : j ≠ r → i = p j → F.Adj i j :=
      fun hr he => he.symm ▸ (h.edge _ hj hr).symm
    have hn : i ≠ r → j ≠ r → j = p i → i = p j → False := by
      intro h₁ h₂ h₃ h₄
      have hd := h.lower i hi h₁
      have hd' := h.lower j hj h₂
      rw [← h₃] at hd
      rw [← h₄] at hd'
      omega
    unfold b adj
    split_ifs <;> grind
  by_contra! hno
  have hstrict : (∑ i ∈ S, ∑ j ∈ S, (b i j + b j i)) <
      ∑ i ∈ S, ∑ j ∈ S, adj F i j := by
    refine sum_lt_sum (fun i hi => sum_le_sum (hle i hi)) ⟨u,hu,?_⟩
    exact sum_lt_sum (hle _ hu) ⟨v,hv,by simp [b,adj,huv,Ne.symm hno.1,Ne.symm hno.2]⟩
  have heq : (∑ i ∈ S, ∑ j ∈ S, (b i j + b j i)) =
      (∑ i ∈ S, ∑ j ∈ S, b i j) + (∑ i ∈ S, ∑ j ∈ S, b i j) := by
    simp only [sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => b j i)]
  rw [heq] at hstrict
  have hb : (∑ i ∈ S, ∑ j ∈ S, adj F i j) + 2 ≤ 2 * S.card := edge_bound ha S ⟨_,h.root⟩
  omega

/-- A vertex set is closed when no prescribed edge leaves it. -/
def Closed (F : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ i ∈ S, ∀ j, F.Adj i j → j ∈ S

omit [Fintype V] in
private theorem Branch.add (h : Branch F S r p d) {u v : V} (hu : u ∈ S) (hv : v ∉ S)
    (he : F.Adj u v) :
    Branch F (insert v S) r (Function.update p v u) (Function.update d v (d u + 1)) := by
  have hrv : r ≠ v := ne_of_mem_of_not_mem h.root hv
  have hvu : u ≠ v := ne_of_mem_of_not_mem hu hv
  refine ⟨mem_insert_of_mem h.root,by simp [hrv,h.fixed],?_,?_,?_⟩
  · intro i hi hr
    rcases mem_insert.mp hi with rfl|hi
    · simp [hu]
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hv)]
      exact mem_insert_of_mem (h.parent i hi hr)
  · intro i hi hr
    rcases mem_insert.mp hi with hi|hi
    · simp [hi,hvu]
    · have hp := h.parent i hi hr
      have hi' := ne_of_mem_of_not_mem hi hv
      have hp' := ne_of_mem_of_not_mem hp hv
      simpa [hi',hp'] using h.lower i hi hr
  · intro i hi hr
    rcases mem_insert.mp hi with hi|hi
    · simpa [hi] using he.symm
    · simpa [ne_of_mem_of_not_mem hi hv] using h.edge i hi hr

/-- Grow the next component in the forest. An already closed set is avoided. -/
theorem component (hS : Closed F S) (hr : r ∉ S) :
    ∃ A : Finset V, Disjoint S A ∧ Closed F A ∧ ∃ p d, Branch F A r p d := by
  let P := fun A : Finset V => Disjoint S A ∧ ∃ p d, Branch F A r p d
  have hbase : P {r} :=
    ⟨by simp [hr],id,fun _ => 0, by simp, rfl, by simp, by simp, by simp⟩
  obtain ⟨A,⟨hdis,p,d,h⟩,hm⟩ := Numbering.maximal_set P ⟨_,hbase⟩
  refine ⟨A,hdis,?_,p,d,h⟩
  intro u hu v he
  by_contra hno
  have hv : v ∉ S := fun hv => disjoint_left.mp hdis (hS v hv u he.symm) hu
  have hnext : P (insert v A) := ⟨by simp [hv,hdis],_,_,h.add hu hno he⟩
  have hb := hm _ hnext
  rw [card_insert_of_notMem hno] at hb
  omega

private structure Extension (G F : SimpleGraph V) (S : Finset V)
    (r : V) (p : V → V) (d : V → ℕ) : Prop extends Branch G S r p d where
  closed : Closed F S
  covered : ∀ i ∈ S, ∀ j, F.Adj i j → p i = j ∨ p j = i

omit [Fintype V] [DecidableEq V] in
theorem Branch.mono (h : Branch F S r p d) (hf : F ≤ G) : Branch G S r p d :=
  { h with edge := fun _ hi hr => hf (h.edge _ hi hr) }

private theorem start (hf : F ≤ G) (ha : Acyclic F) (r : V) :
    ∃ S p d, Extension G F S r p d := by
  obtain ⟨A,_,hc,p,d,h⟩ := component (F := F) (S := ∅) (r := r)
    (by intro i hi; contradiction) (notMem_empty _)
  exact ⟨A,p,d,h.mono hf,hc,fun i hi j he => h.exhausts ha hi (hc i hi j he) he⟩

omit [Fintype V] in
/-- Attach the component rooted at v by the host edge uv. The component
depths are translated together so every strict decrease is preserved. -/
theorem Branch.join {B : Finset V} {u v : V} {q : V → V} {e : V → ℕ}
    (h : Branch G S r p d) (hb : Branch G B v q e) (hdis : Disjoint S B)
    (hu : u ∈ S) (huv : G.Adj u v) :
    ∃ Q D, Branch G (S ∪ B) r Q D ∧ (∀ i ∈ S, Q i = p i) ∧ Q v = u ∧
      (∀ i ∈ B, i ≠ v → Q i = q i) := by
  have hbs {i} (hi : i ∈ B) : i ∉ S := fun hs => disjoint_left.mp hdis hs hi
  have hv := hbs hb.root
  let Q (i) := if i ∈ S then p i else if i = v then u else q i
  let D (i) := if i ∈ S then d i else d u + 1 + e i
  have qa (i) (hi : i ∈ S) : Q i = p i := by simp [Q,hi]
  have qb (i) (hi : i ∈ B) (hne : i ≠ v) : Q i = q i := by simp [Q,hbs hi,hne]
  have qv : Q v = u := by simp [Q,hv]
  have da (i) (hi : i ∈ S) : D i = d i := by simp [D,hi]
  have db (i) (hi : i ∈ B) : D i = d u + 1 + e i := by simp [D,hbs hi]
  refine ⟨Q,D,⟨mem_union_left _ h.root,(qa _ h.root).trans h.fixed,?_,?_,?_⟩,qa,qv,qb⟩
  · intro i hi hir
    rcases mem_union.mp hi with hi|hi
    · rw [qa i hi]
      exact mem_union_left _ (h.parent _ hi hir)
    · by_cases hiv : i = v
      · rw [hiv,qv]
        exact mem_union_left _ hu
      · rw [qb _ hi hiv]
        exact mem_union_right _ (hb.parent _ hi hiv)
  · intro i hi hir
    rcases mem_union.mp hi with hi|hi
    · rw [qa i hi, da i hi, da _ (h.parent _ hi hir)]
      exact h.lower i hi hir
    · by_cases hiv : i = v
      · rw [hiv,qv,da u hu,db v hb.root]
        omega
      · rw [qb _ hi hiv, db i hi, db _ (hb.parent _ hi hiv)]
        exact Nat.add_lt_add_left (hb.lower i hi hiv) _
  · intro i hi hir
    rcases mem_union.mp hi with hi|hi
    · rw [qa _ hi]
      exact h.edge i hi hir
    · by_cases hiv : i = v
      · rw [hiv,qv]
        exact huv.symm
      · rw [qb _ hi hiv]
        exact hb.edge i hi hiv

omit [DecidableEq V] in
theorem crossing (hg : G.Connected) (hr : r ∈ S) (hne : S ≠ univ) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  by_contra! h
  apply hne
  apply eq_univ_of_forall
  intro w
  have hw := hg r w
  rw [SimpleGraph.reachable_iff_reflTransGen] at hw
  induction hw with
  | refl => exact hr
  | tail _ hij ih => exact by_contra fun hn => h _ ih _ hn hij

private theorem Extension.attach (h : Extension G F S r p d) (hf : F ≤ G) (ha : Acyclic F)
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v) :
    ∃ A, S ⊂ A ∧ ∃ q e, Extension G F A r q e := by
  obtain ⟨B,hdis,hc,q,e,hb⟩ := component h.closed hv
  obtain ⟨Q,D,hQ,qa,_,qb⟩ := h.toBranch.join (hb.mono hf) hdis hu huv
  refine ⟨S ∪ B,⟨subset_union_left, fun h' => hv (h' (mem_union_right _ hb.root))⟩,Q,D,hQ,?_,?_⟩
  · intro i hi j hij
    rcases mem_union.mp hi with hi|hi
    · exact mem_union_left _ (h.closed _ hi _ hij)
    · exact mem_union_right _ (hc _ hi _ hij)
  · intro i hi j hij
    rcases mem_union.mp hi with hi|hi
    · rw [qa _ hi,qa _ (h.closed _ hi _ hij)]
      exact h.covered _ hi _ hij
    · have hj := hc i hi j hij
      rcases hb.exhausts ha hi hj hij with hi'|hj'
      · have hne : i ≠ v := by
          intro he
          rw [he,hb.fixed] at hi'
          exact hij.ne (he.trans hi')
        exact Or.inl ((qb _ hi hne).trans hi')
      · have hne : j ≠ v := by
          intro he
          rw [he,hb.fixed] at hj'
          exact hij.ne (he.trans hj').symm
        exact Or.inr ((qb _ hj hne).trans hj')

end Forest

/-- Extend a prescribed forest to a spanning tree, rooted at any specified
vertex. Parent links are host edges with strictly decreasing depth. -/
theorem extend_forest (hg : G.Connected) (hf : F ≤ G)
    (ha : ∀ A : Finset V, A.Nonempty → ∃ v ∈ A, ((Slots.neigh F v) ∩ A).card ≤ 1)
    (r : V) :
    ∃ (p : V → V) (depth : V → ℕ), p r = r ∧
      (∀ v, v ≠ r → depth (p v) < depth v) ∧
      (∀ v, v ≠ r → G.Adj v (p v)) ∧
      (∀ i j, F.Adj i j → p i = j ∨ p j = i) := by
  obtain ⟨A,⟨p,d,h⟩,hm⟩ := Numbering.maximal_set
    (fun A => ∃ p d, Forest.Extension G F A r p d) (Forest.start hf ha r)
  have hall : A = univ := by
    by_contra he
    obtain ⟨u,hu,v,hv,huv⟩ := Forest.crossing hg h.root he
    obtain ⟨B,hs,hb⟩ := h.attach hf ha hu hv huv
    exact (card_lt_card hs).not_ge (hm B hb)
  subst A
  exact ⟨p,d,h.fixed,fun v => h.lower v (mem_univ _),fun v => h.edge v (mem_univ _),
    fun i j => h.covered i (mem_univ _) j⟩

end Gap
