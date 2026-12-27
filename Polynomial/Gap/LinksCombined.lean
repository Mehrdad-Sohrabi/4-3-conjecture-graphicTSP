import Gap.LinksBridge

/-!
# Bridgelessness of the selected tree and its links

A cut crossing only one tree arc must be exactly the lower subtree or
its complement. The requirement at that vertex provides a distinct
crossing link. This argument also applies before and after expanding
virtual stars, with the attachment hypotheses stated explicitly.
-/

namespace Gap.Links

open Finset Labelled Expansion
open scoped Classical
noncomputable section

variable {V E F R K I J W Z : Type} {B : Tree V} {L : Ends V E}
  {base : R → V} {kind : R → Kind K} {site : V → K} {atEnd : E → V → K}

namespace Tree

abbrev Branch (B : Tree V) := {v : V // v ≠ B.root}

def lowerEnd (B : Tree V) (x : B.Branch) := x.val
def upperEnd (B : Tree V) (x : B.Branch) := B.parent x.val

def complete (B : Tree V) (base : R → V) (kind : R → Kind K) :=
  ∀ v, v ≠ B.root → ∃ r, base r = v ∧ kind r = (if B.hasChild v then .internal else .leaf)

/-- A cut going from a tree vertex to its parent and crossing no other
tree arc is its subtree. -/
lemma unique_cut (B : Tree V) (v : B.Branch) (P : V → Prop)
    (h : P v.val) (hp : ¬ P (B.parent v.val))
    (hrest : ∀ w, w ≠ B.root → w ≠ v.val → (P w ↔ P (B.parent w))) :
    ∀ w, P w ↔ B.Below v.val w := by
  have aux (w : V) : (B.Below v.val w → P w) ∧
      (¬ B.Below v.val w → (P w ↔ P B.root)) := by
    induction w using WellFounded.induction (measure B.depth).wf with
    | h w ih =>
      by_cases hroot : w = B.root
      · subst w
        exact ⟨fun h' => (v.property h'.at_root).elim,fun _ => Iff.rfl⟩
      by_cases hv : w = v.val
      · subst w
        exact ⟨fun _ => h,fun h' => (h' (B.refl _)).elim⟩
      have ih' := ih _ (B.down w hroot)
      have he := hrest w hroot hv
      exact ⟨fun h' => he.mpr (ih'.1 (h'.parent hv)),
        fun h' => he.trans (ih'.2 (fun hg => h' (hg.trans (B.parent_step _))))⟩
  have hout : ¬ B.Below v.val (B.parent v.val) := fun h' => hp ((aux _).1 h')
  have h0 : ¬ P B.root := mt ((aux _).2 hout).mpr hp
  exact fun w => ⟨fun h' => by_contra (fun hn => h0 (((aux w).2 hn).mp h')), (aux w).1⟩

def covered (B : Tree V) (u v : F → V) : Prop :=
  ∀ i, i ≠ B.root → ∃ f, B.Below i (u f) ↔ ¬ B.Below i (v f)

theorem covered_noBridge {u v : F → V} (hc : B.covered u v) :
    noBridge (Sum.elim B.lowerEnd u) (Sum.elim B.upperEnd v) := by
  intro S e hs ht
  by_contra hn
  have same (j : B.Branch ⊕ F) (hje : j ≠ e) :
      Sum.elim B.lowerEnd u j ∈ S ↔ Sum.elim B.upperEnd v j ∈ S := by
    by_contra hi
    exact hn ⟨j,hje,by tauto⟩
  cases e with
  | inl x =>
    have hcut := B.unique_cut x (fun i => i ∈ S) hs ht (fun w hw hne =>
      same (.inl ⟨w,hw⟩) (fun he => hne (congrArg Subtype.val (Sum.inl.inj he))))
    obtain ⟨f,hf⟩ := hc x.val x.property
    have hx : u f ∈ S ↔ v f ∈ S := same (.inr f) (by simp)
    rw [hcut,hcut] at hx
    tauto
  | inr f =>
    have hcore := tree_core (a := B.lowerEnd) (b := B.upperEnd) B
      (fun i hi => ⟨⟨i,hi⟩,rfl,rfl⟩) (fun i => i ∈ S) (fun j => same (.inl j) (by simp))
    exact ht ((hcore (u f) (v f)).mp hs)

end Tree

/-- The chosen crossing is oriented by its private requirement, which
can differ from the requirement under consideration. -/
theorem Choice.covered (C : Choice (B.tests site atEnd base kind) L)
    (hc : B.complete base kind) : B.covered C.tail C.head := by
  intro i hi
  obtain ⟨r,hr,hk⟩ := hc i hi
  obtain ⟨e,he⟩ := C.covers_test r
  have hin (w : V) (h : w ∈ (B.tests site atEnd base kind).lower r) : B.Below i w := by
    rw [← hr]; exact Tree.in_subtree h
  have hout (w : V) (ho : (B.tests site atEnd base kind).out r e.val w) :
      ¬ B.Below i w := by
    intro h
    have hlow := ho.1
    have hallow := ho.2
    change w ∉ B.shore site (base r) (kind r) at hlow
    change Tree.allowed atEnd (base r) (kind r) e.val w at hallow
    rw [hr,hk] at hlow hallow
    split at hlow <;> rename_i hcond
    · rw [ite_eq_left hcond] at hallow
      exact hlow ⟨h,hallow⟩
    · exact hlow h
  refine ⟨e,?_⟩
  rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact iff_of_true (hin _ h1) (hout _ h2)
  · exact iff_of_false (hout _ h2) (not_not.mpr (hin _ h1))

theorem Network.ordered_and_bridgeless {G : SimpleGraph W} [Fintype W] [Fintype V] [Fintype E]
    (N : Network B G E I K) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card W)
    (hv : ∀ r, N.valid (base r) (kind r)) (hc : B.complete base kind) :
    ∃ (C : Choice (B.tests N.site N.atEnd base kind) N.links) (f : V → ℕ),
      Function.Injective C.tail ∧ (∀ v, v ≠ B.root → f (B.parent v) < f v) ∧
      (∀ e, f (C.head e) < f (C.tail e)) ∧
      noBridge (Sum.elim B.lowerEnd C.tail) (Sum.elim B.upperEnd C.head) := by
  obtain ⟨C,f,hu,hd,hl⟩ := N.orient hg hn base kind hv
  exact ⟨C,f,hu,hd,hl,Tree.covered_noBridge (C.covered hc)⟩

private lemma noBridge_pull {a b : E → V} (h : noBridge a b) {x y : F → V} (m : F → E)
    (hm : Function.Surjective m) (ha : ∀ f, a (m f) = x f) (hb : ∀ f, b (m f) = y f) :
    noBridge x y := by
  intro S f hf hf'
  obtain ⟨e,hne,he⟩ := h S (m f) (by rwa [ha]) (by rwa [hb])
  obtain ⟨g,rfl⟩ := hm e
  rw [ha,hb] at he
  exact ⟨g,fun h => hne (congrArg m h),he⟩

/-- Keep all tree arcs and the direct links. Replace the other labels
by the disjoint attaching trees. The expanded graph is bridgeless. -/
theorem expanded_noBridge [Fintype V] [Fintype Z] {u v : F → V} (hc : B.covered u v)
    (direct : F → Prop) {c d : J → V ⊕ Z} {exit : I → V}
    {owner : Z → I} {star : {e // ¬direct e} → I} {depth : Z → ℕ}
    (h : Attached (fun e : {e // ¬direct e} => u e.val)
      (fun e => v e.val) c d exit owner star depth) :
    noBridge (expand (Sum.elim B.lowerEnd (fun e : {e // direct e} => u e.val)) c)
      (expand (Sum.elim B.upperEnd (fun e : {e // direct e} => v e.val)) d) := by
  apply h.noBridge
  · exact tree_core B (fun i hi => ⟨.inl ⟨i,hi⟩,rfl,rfl⟩)
  let m : (B.Branch ⊕ {e // direct e}) ⊕ {e // ¬direct e} → B.Branch ⊕ F :=
    Sum.elim (Sum.elim Sum.inl (fun e => .inr e.val)) (fun e => .inr e.val)
  refine noBridge_pull (Tree.covered_noBridge hc) m ?_ ?_ ?_
  · rintro (x|e)
    · exact ⟨.inl (.inl x),rfl⟩
    by_cases he : direct e
    · exact ⟨.inl (.inr ⟨e,he⟩),rfl⟩
    · exact ⟨.inr ⟨e,he⟩,rfl⟩
  · rintro ((x|e)|e) <;> rfl
  · rintro ((x|e)|e) <;> rfl

end
end Gap.Links
