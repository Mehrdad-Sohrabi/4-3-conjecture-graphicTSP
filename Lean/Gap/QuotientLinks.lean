import Gap.QuotientTree

/-!
# Orienting physical links on the full contraction

The host before contraction is two-vertex-connected. On the quotient
we can test every subtree, proper descendants at noncut vertices,
and every active child site of every nonsingleton member. These tests
do not require the whole quotient to be two-vertex-connected.
-/
noncomputable section
namespace Gap.Contraction.Plan
open Finset Links
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  (P : Plan M G) {A B : Member M} {i j : V}

def crosses (A : Member M) (k : Kind V) :=
  ∃ e : P.Link, ∃ a b, P.ends.joins e a b ∧
    a ∈ P.tree.shore P.upper A k ∧ P.tree.away P.upper P.atEnd A k e b

omit [DecidableEq V] in
lemma whole (hg : Bridgeless G) (ha : A ≠ P.tree.root) : P.crosses A .leaf := by
  let S := univ.filter fun i => P.tree.Below A (part M i)
  have mem (i : V) : i ∈ S ↔ P.tree.Below A (part M i) := by simp [S]
  have hl := (mem _).mpr (show P.tree.Below A (part M (P.lower A)) by
    rw [P.lo]; exact P.tree.refl _)
  have hr : P.upper A ∉ S := by
    intro h
    have hh := (mem _).mp h
    rw [P.hi] at hh
    exact (P.tree.down A ha).not_ge hh.depth
  obtain ⟨i,hi,j,hj,he,hne⟩ := hg S _ _ hl hr (P.adj A ha)
  have hi' := (mem _).mp hi
  have hj' := mt (mem _).mpr hj
  have hn : part M i ≠ part M j := fun e => hj' (e ▸ hi')
  have hf : P.Free i j := by
    refine ⟨?_,P.down_free (fun h => hj' (hi'.trans h))⟩
    intro h
    have eq : part M i = A := by
      by_contra hh
      exact hj' ((P.parent_of_pair h.2) ▸ hi'.parent hh)
    rw [eq] at h
    exact hne.elim (fun h' => h' h.1.symm) (fun h' => h' h.2.symm)
  obtain ⟨e,h,_⟩ := P.pick he hn hf
  exact ⟨e,_,_,h,hi',hj',trivial⟩

omit [DecidableEq V] in
lemma direct {k : Kind V} (he : G.Adj i j)
    (hi : part M i ∈ P.tree.shore P.upper A k) (hin : part M i ≠ A)
    (hj : part M j ∉ P.tree.shore P.upper A k) (hjn : part M j ≠ A) :
    P.crosses A k := by
  have hn : part M i ≠ part M j := fun e => hj (e ▸ hi)
  have hf : P.Free i j := by
    refine ⟨?_,P.down_free (fun h => hj (Links.Tree.closed hi h))⟩
    intro h
    have hp := P.parent_of_pair h.2
    have hr := (Links.Tree.in_subtree hi).parent hin
    have hs := P.tree.parent_step (part M i)
    rw [hp] at hr hs
    exact hj (Links.Tree.between hi hr hjn hs)
  obtain ⟨e,h,_⟩ := P.pick he hn hf
  exact ⟨e,_,_,h,hi,hj,Links.Tree.allowed_away _ _ hjn⟩

omit [DecidableEq V] in
lemma descendants (hn : Noncut (graph M G) A) (ha : A ≠ P.tree.root)
    (hc : P.tree.hasChild A) : P.crosses A .internal := by
  let S := univ.filter fun a => a ∈ P.tree.shore P.upper A .internal
  have mem (a) : a ∈ S ↔ a ∈ P.tree.shore P.upper A .internal := by simp [S]
  obtain ⟨B,hb,hp⟩ := hc
  have hr : P.tree.root ∉ S := fun h => ha ((mem _).mp h).1.at_root
  obtain ⟨a,hsa,b,hsb,hne,_,i,j,rfl,rfl,he⟩ := hn S
    (fun h => ((mem _).mp h).2 rfl)
    ⟨B,(mem _).mpr ⟨hp ▸ P.tree.parent_step B,hb⟩⟩ ⟨_,hr,ha.symm⟩
  exact P.direct he ((mem _).mp hsa) ((mem _).mp hsa).2 (mt (mem _).mpr hsb) hne

omit [DecidableEq V] in
lemma site (hg : TwoConnected G) (hn : ¬Plain A)
    (hb : B ≠ A) (hp : P.tree.parent B = A) : P.crosses A (.site (P.upper B)) := by
  let c := P.upper B
  let S := P.tree.shore P.upper A (.site c)
  have ha : A ∉ S := by
    rintro ⟨D,hd,hd',_,h⟩
    exact hd (h.antisymm (hd' ▸ P.tree.parent_step D))
  have hc : part M c = A := (P.hi B).trans hp
  obtain ⟨w,hw,hwc⟩ := other_site hn c
  obtain ⟨i,j,he,hi,hj,hne⟩ := lift_cut hg S c (hc.symm ▸ ha)
    ⟨B,B,hb,hp,rfl,P.tree.refl B⟩ ⟨w,hw.symm ▸ ha,hwc⟩
  have hin : part M i ≠ A := fun h => ha (h ▸ hi)
  by_cases hjn : part M j = A
  · have hnij : part M i ≠ part M j := fun e => hin (e.trans hjn)
    have hf : P.Free i j := by
      refine ⟨?_,P.down_free (fun h => hj (Links.Tree.closed hi h))⟩
      intro h
      obtain ⟨D,hd,hd',hdc,hdw⟩ := hi
      have hpar := (P.parent_of_pair h.2).trans hjn
      have eq := Links.Tree.same_child hd hd' hin hpar hdw (P.tree.refl _)
      exact hne (h.2.symm.trans ((congrArg P.upper eq.symm).trans hdc))
    obtain ⟨e,h,_,h'⟩ := P.pick he hnij hf
    exact ⟨e,_,_,h,hi,hj,fun _ hh => hne (h'.symm.trans hh)⟩
  exact P.direct he hi hin hj hjn

/-- Subtree tests for all nonroots, proper descendants for internal
noncut members, and every child incidence on a nonsingleton member. -/
inductive Request : Type where
  | whole (A : Member M) (ha : A ≠ P.tree.root)
  | internal (A : Member M) (ha : A ≠ P.tree.root) (hc : P.tree.hasChild A)
      (hn : Noncut (graph M G) A)
  | site (A B : Member M) (hn : ¬Plain A) (hb : B ≠ A) (hp : P.tree.parent B = A)

def base : P.Request → Member M
  | .whole A _ => A
  | .internal A _ _ _ => A
  | .site A _ _ _ _ => A

def kind : P.Request → Kind V
  | .whole _ _ => .leaf
  | .internal _ _ _ _ => .internal
  | .site _ B _ _ _ => .site (P.upper B)

def tests := P.tree.tests P.upper P.atEnd P.base P.kind

abbrev Selection := Choice P.tests P.ends

omit [DecidableEq V] in
lemma cuts (C : P.Selection) : P.tree.covered C.tail C.head := by
  intro A hA
  obtain ⟨e,h⟩ := C.covers_test (.whole A hA)
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨e,iff_of_true h1 h2.1⟩
  · exact ⟨e,iff_of_false h2.1 (not_not.mpr h1)⟩

omit [DecidableEq V] in
theorem orient (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) :
    ∃ (C : P.Selection) (f : Member M → ℕ), Function.Injective C.tail ∧
      (∀ A, A ≠ P.tree.root → f (P.tree.parent A) < f A) ∧
      (∀ e, f (C.head e) < f (C.tail e)) ∧
      Labelled.noBridge (Sum.elim P.tree.lowerEnd C.tail) (Sum.elim P.tree.upperEnd C.head) := by
  have hall (r : P.Request) : ∃ e, P.tests.covers P.ends r e := by
    cases r with
    | whole A ha => exact P.whole (hg.bridgeless hn) ha
    | internal A ha hc hn => exact P.descendants hn ha hc
    | site A B hn hb hp => exact P.site hg hn hb hp
  obtain ⟨C,f,ht,hp,he⟩ := P.tree.orient_tests P.upper P.atEnd P.base P.kind hall
  exact ⟨C,f,ht,hp,he,Links.Tree.covered_noBridge (P.cuts C)⟩

end Gap.Contraction.Plan
