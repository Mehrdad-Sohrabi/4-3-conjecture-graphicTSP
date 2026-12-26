import Gap.QuotientCharge

/-!
# Physical sites of the chosen directed augmentation

The tree and selected links have a simultaneous order, one edge going
to the parent and at most one additional edge per nonroot. Retaining
the sites gives actual edges of the original graph and makes it possible
to test the effect of deleting a site.
-/
noncomputable section
namespace Gap.Contraction.Plan
open Finset Links
open scoped Classical

variable {V : Type} [Fintype V] {M G : SimpleGraph V} {P : Plan M G}
  (C : P.Selection)

abbrev Arc := P.tree.Branch ⊕ ↥C.chosen

def src : Arc C → Member M := Sum.elim P.tree.lowerEnd C.tail
def dst : Arc C → Member M := Sum.elim P.tree.upperEnd C.head

def start : Arc C → V :=
  Sum.elim (fun a => P.lower a.val) (fun e => P.atEnd e.val (C.tail e))

def finish : Arc C → V :=
  Sum.elim (fun a => P.upper a.val) (fun e => P.atEnd e.val (C.head e))

lemma physical_arc (e : Arc C) : G.Adj (start C e) (finish C e) ∧
    part M (start C e) = src C e ∧ part M (finish C e) = dst C e := by
  cases e with
  | inl e => exact ⟨P.adj _ e.property,P.lo _,P.hi _⟩
  | inr e =>
    obtain ⟨he,h1,h2,_⟩ := P.physical (C.joins e)
    exact ⟨he,h1,h2⟩

lemma avoids (e : ↥C.chosen) :
    ¬ M.Adj (start C (.inr e)) (finish C (.inr e)) := by
  obtain ⟨_,h1,h2,he⟩ := P.physical (C.joins e)
  apply P.foreign he
  rw [h1,h2]
  intro h
  have hi := C.inside e
  rw [h] at hi
  exact (C.outside e).1 hi

lemma preset {i j : V} (h : M.Adj i j) (hn : part M i ≠ part M j) :
    ∃ e : P.tree.Branch, (start C (.inl e) = i ∧ finish C (.inl e) = j) ∨
      (start C (.inl e) = j ∧ finish C (.inl e) = i) := by
  have aux {i j} (hne : part M i ≠ part M j) (he : P.upper (part M i) = j) :
      part M i ≠ P.tree.root := by
    intro hh
    have hp := P.parent_of_pair he
    rw [hh,P.tree.fixed] at hp
    exact hne (hh.trans hp)
  rcases P.retained h hn with he|he
  · exact ⟨⟨_,aux hn he.2⟩,.inl he⟩
  exact ⟨⟨_,aux hn.symm he.2⟩,.inr he⟩

lemma no_root (e : Arc C) : src C e ≠ P.tree.root := by
  cases e with
  | inl e => exact e.property
  | inr e =>
    change C.tail e ≠ P.tree.root
    intro h
    have hi := C.inside e
    rw [h] at hi
    exact (C.outside e).1 (Links.Tree.closed hi (P.tree.below_root _))

lemma outlets {A} (ha : A ≠ P.tree.root) :
    1 ≤ (univ.filter (fun e => src C e = A)).card ∧
      (univ.filter (fun e => src C e = A)).card ≤ 2 := by
  let S := univ.filter fun e => src C e = A
  let a : Arc C := .inl ⟨A,ha⟩
  have hm : a ∈ S := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hp : 0 < S.card := card_pos.mpr ⟨a,hm⟩
  have rest (e) (he : e ∈ S.erase a) : ∃ f, C.tail f = A ∧ e = .inr f := by
    obtain ⟨hne,he⟩ := mem_erase.mp he
    cases e with
    | inr f => exact ⟨f,(mem_filter.mp he).2,rfl⟩
    | inl v => exact (hne (congrArg Sum.inl (Subtype.ext (mem_filter.mp he).2))).elim
  have hu := C.unique_tail (P.tree.prefixProperty P.upper P.atEnd P.base P.kind)
  have hh : (S.erase a).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he d hd
    obtain ⟨f,hf,rfl⟩ := rest _ he
    obtain ⟨g,hg,rfl⟩ := rest _ hd
    rw [hu (hf.trans hg.symm)]
  rw [card_erase_of_mem hm] at hh
  change 1 ≤ S.card ∧ S.card ≤ 2
  omega

lemma injective (h : Function.Injective C.tail) :
    Function.Injective (fun e => (start C e,finish C e)) := by
  intro e d he
  have hs : src C e = src C d :=
    (physical_arc C e).2.1.symm.trans
      ((congrArg (part M) (congrArg Prod.fst he)).trans (physical_arc C d).2.1)
  have mixed (a : P.tree.Branch) (b : ↥C.chosen)
      (h : (start C (.inl a),finish C (.inl a)) = (start C (.inr b),finish C (.inr b))) :
      False := by
    obtain ⟨_,h1,_,hf⟩ := P.physical (C.joins b)
    have lo : P.lower a.val = P.atEnd b.val (C.tail b) := congrArg Prod.fst h
    have hi : P.upper a.val = P.atEnd b.val (C.head b) := congrArg Prod.snd h
    apply hf.1
    rw [← lo,← hi,P.lo]
    exact ⟨rfl,rfl⟩
  cases e with
  | inl a =>
    cases d with
    | inl b => exact congrArg Sum.inl (Subtype.ext hs)
    | inr b => exact (mixed a b he).elim
  | inr a =>
    cases d with
    | inl b => exact (mixed b a he.symm).elim
    | inr b => exact congrArg Sum.inr (h hs)

end Gap.Contraction.Plan
