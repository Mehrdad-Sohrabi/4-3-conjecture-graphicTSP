import Gap.QuotientHost
import Gap.LinksCombined

/-!
# Realizing a tree containing all prescribed edges

Choose physical representatives of parent links, always giving priority
to the prescribed edge if there is one. Other edges with the same quotient
ends remain eligible as covering links.
-/
noncomputable section
namespace Gap.Contraction
open Finset Slots Links
open scoped Classical
variable {V : Type} {M G : SimpleGraph V} {i j : V} {A B : Member M}

structure Plan (M G : SimpleGraph V) where
  tree : Links.Tree (Member M)
  lower : Member M → V
  upper : Member M → V
  lo : ∀ A, part M (lower A) = A
  hi : ∀ A, part M (upper A) = tree.parent A
  adj : ∀ A, A ≠ tree.root → G.Adj (lower A) (upper A)
  retained : ∀ ⦃i j⦄, M.Adj i j → part M i ≠ part M j →
    (lower (part M i) = i ∧ upper (part M i) = j) ∨
    (lower (part M j) = j ∧ upper (part M j) = i)

lemma grow [Fintype V] (hm : M ≤ G) (hg : G.Connected) (r : Member M) :
    ∃ P : Plan M G, P.tree.root = r := by
  obtain ⟨p,d,hfix,hdec,hhost,hforest⟩ :=
    extend_forest (connected M hg) (graph_mono hm) (forest M) r
  have lift (A : Member M) : ∃ i j, part M i = A ∧ part M j = p A ∧
      (A ≠ r → G.Adj i j) ∧ ((prescribed M).Adj A (p A) → M.Adj i j) := by
    by_cases hf : (prescribed M).Adj A (p A)
    · obtain ⟨_,i,j,hi,hj,h⟩ := hf
      exact ⟨i,j,hi,hj,fun _ => hm h,fun _ => h⟩
    by_cases ha : A = r
    · obtain ⟨i,hi⟩ := onto M A
      exact ⟨i,i,hi,by rw [hi,ha,hfix],fun h => (h ha).elim,fun h => (hf h).elim⟩
    obtain ⟨_,i,j,hi,hj,h⟩ := hhost _ ha
    exact ⟨i,j,hi,hj,fun _ => h,fun h => (hf h).elim⟩
  choose x y hx hy hadj he using lift
  refine ⟨⟨⟨p,r,d,hfix,hdec⟩,x,y,hx,hy,hadj,?_⟩,rfl⟩
  have direct {i j : V} (h : M.Adj i j) (hn : part M i ≠ part M j)
      (hp : p (part M i) = part M j) : x (part M i) = i ∧ y (part M i) = j := by
    have ha := collapse M h hn
    have hA := he (part M i) (by rw [hp]; exact ha)
    exact (unique h hn hA (hx _) ((hy _).trans hp)).imp Eq.symm Eq.symm
  intro i j h hn
  exact (hforest _ _ (collapse M h hn)).imp (direct h hn) (direct h.symm hn.symm)

namespace Plan
variable (P : Plan M G)

lemma retains {i j} (h : M.Adj i j) (hn : part M i ≠ part M j) :
    P.tree.parent (part M i) = part M j ∨ P.tree.parent (part M j) = part M i := by
  rcases P.retained h hn with he|he
  · exact .inl ((P.hi _).symm.trans (congrArg (part M) he.2))
  exact .inr ((P.hi _).symm.trans (congrArg (part M) he.2))

lemma small_leaf [Fintype V] (hn : ¬P.tree.hasChild A) :
    (neigh (prescribed M) A).card ≤ 1 := by
  have eq (B) (he : B ∈ neigh (prescribed M) A) : P.tree.parent A = B := by
    obtain ⟨hne,i,j,hi,hj,h⟩ := mem_neigh.mp he
    subst A B
    exact (P.retains h hne).resolve_right (fun h => hn ⟨_,hne.symm,h⟩)
  exact card_le_one.mpr (fun _ h _ g => (eq _ h).symm.trans (eq _ g))

def Free (i j : V) :=
  ¬(P.lower (part M i) = i ∧ P.upper (part M i) = j) ∧
  ¬(P.lower (part M j) = j ∧ P.upper (part M j) = i)

lemma free_reverse (h : P.Free i j) : P.Free j i := h.symm

lemma foreign (h : P.Free i j) (hn : part M i ≠ part M j) : ¬ M.Adj i j :=
  fun he => (P.retained he hn).elim h.1 h.2

lemma parent_of_pair (h : P.upper (part M i) = j) :
    P.tree.parent (part M i) = part M j := (P.hi _).symm.trans (congrArg (part M) h)

lemma down_free (h : ¬P.tree.Below (part M i) (part M j)) :
    ¬(P.lower (part M j) = j ∧ P.upper (part M j) = i) :=
  fun he => h ((P.parent_of_pair he.2) ▸ P.tree.parent_step _)

variable [Fintype V]

abbrev Link := {e : Edge M G // P.Free e.val.1 e.val.2}

def ends : Ends (Member M) P.Link := ⟨fun e => left e.val, fun e => right e.val⟩

def atEnd (e : P.Link) (A : Member M) :=
  if left e.val = A then e.val.val.1 else e.val.val.2

lemma pick (he : G.Adj i j) (hn : part M i ≠ part M j) (hf : P.Free i j) :
    ∃ e : P.Link, P.ends.joins e (part M i) (part M j) ∧
      P.atEnd e (part M i) = i ∧ P.atEnd e (part M j) = j := by
  obtain ⟨e,h|h⟩ := labelled he hn
  · refine ⟨⟨e,by rw [h]; exact hf⟩, .inl ?_, ?_⟩
    · simp [ends,left,right,h]
    · simp [atEnd,left,h,hn]
  · refine ⟨⟨e,by rw [h]; exact P.free_reverse hf⟩, .inr ?_, ?_⟩
    · simp [ends,left,right,h]
    · simp [atEnd,left,h,hn.symm]

lemma physical {e : P.Link} (h : P.ends.joins e A B) :
    G.Adj (P.atEnd e A) (P.atEnd e B) ∧
    part M (P.atEnd e A) = A ∧ part M (P.atEnd e B) = B ∧
    P.Free (P.atEnd e A) (P.atEnd e B) := by
  have hl : P.atEnd e (P.ends.a e) = e.val.val.1 := ite_eq_left rfl
  have hr : P.atEnd e (P.ends.b e) = e.val.val.2 := ite_eq_right (loopless e.val)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [hl,hr]
    exact ⟨e.val.property.1,rfl,rfl,e.property⟩
  · rw [hl,hr]
    exact ⟨e.val.property.1.symm,rfl,rfl,P.free_reverse e.property⟩

end Plan
end Gap.Contraction
