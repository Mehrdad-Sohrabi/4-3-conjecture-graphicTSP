import Gap.QuotientExpansion
import Gap.Assembly

/-!
# From the cover to the input of the assembly calculation

This construction uses a full spanning tree, before any optional
pruning, splitting of members, or further ear choices. It supplies
a concrete physical parity instance and exact per-member budgets.
Using those budgets to realize the local solutions is a separate
hypothesis in the last reduction.
-/
noncomputable section
namespace Gap.Cover
open Finset Slots Contraction Labelled
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (C : Cover G)

/-- The quotient uses distinct physical labels for parallel host edges.
The prescribed forest forgets labels, since its sites are unique. -/
theorem contraction (hG : TwoConnected G) (hn : 3 ≤ Fintype.card V) :
    (graph C.packing G).Connected ∧ Forest.Acyclic (prescribed C.packing) ∧
    noBridge (left (M:=C.packing) (G:=G)) right ∧
    (∀ A : C.Piece, Contraction.Plain A → Noncut (graph C.packing G) A) ∧
    (∀ A : C.Piece, TwoConnected (inside A) ∧ Subcubic (inside A)) ∧
    (∑ A : C.Piece, (fiber A).card) = Fintype.card V ∧
    (∑ A : C.Piece, C.allowance A) = C.defect := by
  have hs : Subcubic C.packing := C.subcubic
  exact ⟨Contraction.connected _ (hG.connected hn),forest _,bridgeless _ (hG.bridgeless hn),
    fun _ h => noncut hG h,fun A => ⟨member_twoConnected hs A,hs.part _⟩,
    total _,C.total_allowance⟩

structure Augmentation where
  plan : Plan C.packing G
  links : plan.Selection
  rank : C.Piece → ℕ
  tails : Function.Injective links.tail
  down : ∀ e, rank (Plan.dst links e) < rank (Plan.src links e)
  noBridges : noBridge (Plan.src links) (Plan.dst links)

theorem augment (hG : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece) :
    ∃ H : C.Augmentation, H.plan.tree.root = r := by
  obtain ⟨P,hr⟩ := grow C.packing_host (hG.connected hn) r
  obtain ⟨L,f,ht,hp,he,hb⟩ := P.orient hG hn
  refine ⟨⟨P,L,f,ht,?_,hb⟩,hr⟩
  rintro (u|e)
  · exact hp u.val u.property
  · exact he e

/-- A charge in thirds. The selected root alone receives the requested
global saving. -/
def credit (r : C.Piece) (saving : ℝ) (A : C.Piece) : ℝ :=
  4 * (fiber A).card + 2 * C.allowance A - if A = r then saving else 0

lemma credit_total (r : C.Piece) (saving : ℝ) :
    ∑ A, C.credit r saving A = 4 * (Fintype.card V : ℝ) + 2 * C.defect - saving := by
  simp [credit,sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,
    Contraction.total,C.total_allowance]

namespace Augmentation
open Contraction.Plan
variable {C} (H : C.Augmentation)

/-- Projection of a site test to a selected physical link. The crossing
may be taken in either direction. Returning to the tested member is
permitted only at a different site. -/
lemma active_site (A B : C.Piece) (hn : ¬ Contraction.Plain A)
    (hb : B ≠ A) (hp : H.plan.tree.parent B = A) :
    let D := H.plan.tree.shore H.plan.upper A (.site (H.plan.upper B))
    ∃ e : ↥H.links.chosen, ∃ i j, (i = start H.links (.inr e) ∧ j = finish H.links (.inr e) ∨
      j = start H.links (.inr e) ∧ i = finish H.links (.inr e)) ∧
      C.owner i ∈ D ∧ C.owner j ∉ D ∧ j ≠ H.plan.upper B := by
  let D := H.plan.tree.shore H.plan.upper A (.site (H.plan.upper B))
  obtain ⟨e,h⟩ := H.links.covers_test (.site A B hn hb hp)
  obtain ⟨_,h1,h2,_⟩ := H.plan.physical (H.links.joins e)
  have avoid (v) (ho : H.plan.tree.away H.plan.upper H.plan.atEnd A
      (.site (H.plan.upper B)) e.val v) (hv : part C.packing (H.plan.atEnd e.val v) = v) :
      H.plan.atEnd e.val v ≠ H.plan.upper B := by
    intro hh
    rw [hh,H.plan.hi,hp] at hv
    exact ho.2 hv.symm hh
  change C.owner (start H.links (.inr e)) = H.links.tail e at h1
  change C.owner (finish H.links (.inr e)) = H.links.head e at h2
  rcases h with ⟨hi,ho⟩|⟨hi,ho⟩
  · refine ⟨e,_,_,.inl ⟨rfl,rfl⟩,?_,?_,avoid _ ho h2⟩
    · exact h1.symm ▸ (show H.links.tail e ∈ D from hi)
    · exact h2.symm ▸ (show H.links.head e ∉ D from ho.1)
  · refine ⟨e,_,_,.inr ⟨rfl,rfl⟩,?_,?_,avoid _ ho h1⟩
    · exact h2.symm ▸ (show H.links.head e ∈ D from hi)
    · exact h1.symm ▸ (show H.links.tail e ∉ D from ho.1)

/-- All selected arcs strictly decrease on members, even when both
physical endpoints are restored. -/
lemma ordered (e : Arc H.links) :
    H.rank (C.owner (finish H.links e)) < H.rank (C.owner (start H.links e)) := by
  unfold owner
  rw [(physical_arc H.links e).2.1,(physical_arc H.links e).2.2]
  exact H.down e

/-- A tree incidence at a plain nonleaf can be bypassed through
proper descendants. -/
lemma bypass (hg : TwoConnected G) (A : C.Piece) (hp : Contraction.Plain A)
    (ha : A ≠ H.plan.tree.root) (hc : H.plan.tree.hasChild A) :
    ∃ e : ↥H.links.chosen, ∃ x y,
      ((H.links.tail e = x ∧ H.links.head e = y) ∨
       (H.links.head e = x ∧ H.links.tail e = y)) ∧
       H.plan.tree.Below A x ∧ x ≠ A ∧ ¬ H.plan.tree.Below A y := by
  obtain ⟨e,h⟩ := H.links.covers_test (.internal A ha hc (noncut hg hp))
  rcases h with ⟨hi,ho⟩|⟨hi,ho⟩
  · exact ⟨e,_,_,.inl ⟨rfl,rfl⟩,hi.1,hi.2,fun h => ho.1 ⟨h,ho.2⟩⟩
  · exact ⟨e,_,_,.inr ⟨rfl,rfl⟩,hi.1,hi.2,fun h => ho.1 ⟨h,ho.2⟩⟩


/-- Discharge the graph, parity, and accounting fields of a Section 13
assembly plan. Local realizations and their length estimates are
explicit hypotheses. Each account is charged by the size and defect of
its own member, with a single root saving. -/
theorem hasPlan (saving : ℝ) (root : V) (rank : V → ℕ)
    (account : V → Label H.links → C.Piece)
    (expand : ∀ {I : Type} [Fintype I] (p : I → ℝ) (B : I → Label H.links → Bool),
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∀ i v, Even ((inc (a H.links) (b H.links) v).filter fun e => B i e).card ∧
        ((inc (a H.links) (b H.links) v).card = 3 →
          ((inc (a H.links) (b H.links) v).filter fun e => B i e).card = 2)) →
      (∀ e, (∑ i, if B i e then p i else 0) = 2 / 3) →
      ∃ m : I → C.Piece → Assembly.Piece V,
        (∀ i, Assembly.Realization G (a H.links) (b H.links) id account root rank (B i) (m i)) ∧
          ∀ k, ∑ i, p i * (3 * length (m i k)) ≤ C.credit H.plan.tree.root saving k) :
    Assembly.HasPlan C saving := by
  refine ⟨V,Label H.links,C.Piece,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨?_⟩⟩
  exact ⟨a H.links,b H.links,fun e => (Plan.host H.links C.packing_host e).ne,
    expanded H.links,id,account,root,rank,C.credit H.plan.tree.root saving,
    (C.credit_total _ _).le,expand⟩

end Augmentation
end Gap.Cover
