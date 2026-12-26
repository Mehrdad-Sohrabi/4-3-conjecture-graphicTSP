import Gap.EarGuardRun

/-! # The labeled spanning forest on the physical packing -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)

def marked (i j : C.Piece) (e : Edge C.packing G) :=
  C.exterior.joins e i j ∧ C.packing.Adj e.val.1 e.val.2

lemma marked_symm (i j : C.Piece) : C.marked i j = C.marked j i := by
  funext e
  exact propext ⟨fun h => ⟨h.1.symm,h.2⟩,fun h => ⟨h.1.symm,h.2⟩⟩

lemma marked_edge {i j : C.Piece} (h : (prescribed C.packing).Adj i j) :
    ∃ e, C.marked i j e := by
  obtain ⟨hn,x,y,rfl,rfl,h⟩ := h
  obtain ⟨e,he,hp⟩ := host_label (C.packing_host h) hn
  refine ⟨_,he,?_⟩
  rcases hp with hh|hh
  · rw [hh];exact h
  rw [hh];exact h.symm

def pickMark (p : Edge C.packing G → Prop) : Option (Edge C.packing G) :=
  if h : ∃ e, p e then some h.choose else none

def rail : Layer.Rail C.exterior (prescribed C.packing) where
  label i j := C.pickMark (C.marked i j)
  symm i j := congrArg C.pickMark (C.marked_symm i j)
  joins i j h := by
    have hh := C.marked_edge h
    refine ⟨_,?_,hh.choose_spec.1⟩
    rw [pickMark,dite_eq_left hh]

lemma rail_contact {x y : V} (h : C.packing.Adj x y) (hn : C.owner x ≠ C.owner y)
    {e} (he : C.rail.label (C.owner x) (C.owner y) = some e) : C.contact (C.owner x) e = x := by
  have hh : ∃ e, C.marked (C.owner x) (C.owner y) e := C.marked_edge (collapse _ h hn)
  change C.pickMark (C.marked (C.owner x) (C.owner y)) = some e at he
  rw [pickMark,dite_eq_left hh] at he
  obtain rfl := Option.some.inj he
  let e := hh.choose
  have hm : C.marked (C.owner x) (C.owner y) e := hh.choose_spec
  rcases hm.1 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hx := (Contraction.unique h hn hm.2 h₁ h₂).1
    exact (ite_eq_left h₁).trans hx.symm
  have hx := (Contraction.unique h hn hm.2.symm h₂ h₁).1
  have hne : C.owner e.val.1 ≠ C.owner x := fun hh => hn (hh.symm.trans h₁)
  exact (ite_eq_right hne).trans hx.symm

variable (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece)

include hg hn in
theorem forest_layout :
    ∃ X : Wiring C.packing G, X.outs r = ∅ ∧ X.GoodGroup ({r}ᶜ) ∧
      ∀ k j, (prescribed C.packing).Adj k j → Layer.Recorded C.rail C.mixed X.labels X.rank k j := by
  have hp : Earlier C.exterior ({r}ᶜ) ∅ := by
    refine ⟨⟨r,by simp⟩,by simp,?_,?_⟩
    · intro c hc i hi j hj
      simp only [mem_compl,not_not,mem_singleton] at hi hj
      rw [hi,hj]
    intro _ e
    exact (notMem_empty _ e.property).elim
  have hR (x : C.Piece) (hx : x ∈ ({r} : Finset C.Piece)ᶜ) : Adequate (C.mixed x) :=
    C.mixed_adequate hg hn (r:=r) (by simpa using hx)
  have hs : prescribed C.packing ≤ Separation.graph C.exterior :=
    fun _ _ he => host_adj (graph_mono C.packing_host he)
  obtain ⟨old,hr,ho⟩ := Layer.compatible (host_access (hg.connected hn) hp.root) hR
    (fun _ _ => C.mixed_adequate hg hn)
  have hforest : Forest.Acyclic (V:=C.Piece) (prescribed C.packing) := by
    convert Contraction.forest C.packing using 1
  obtain ⟨F,hF⟩ := Layer.guard_run (V:=C.Piece) C.rail hs hforest
    (A:=C.mandatory) (fun i j he => .inr ⟨j,he⟩)
    (Layer.Parents.first (V:=C.Piece) _ _ r) Contraction.loopless hr hR hp.root ho
  have H := hp.bridgeless hF.run.solid (empty_subset F) Subset.rfl
  obtain ⟨f,_,ht,hlog⟩ := hF.order F (hp.prior (empty_subset F)) Subset.rfl (fun _ => 0)
  let X := placed C F H f
  refine ⟨X,?_,X.ordered_group ht ⟨Subset.rfl,fun d _ => d.property⟩
    (hp.prior (empty_subset F)) hp.root,?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨d,_,hd⟩ := X.outgoing_label _ he
    have hx : part C.packing (X.stop d) ≠ r := fun h => X.unequal d (hd.trans h.symm)
    exact (X.lower d).not_gt (ht.above _ (by simp [hx]) _ (by simp [hd]))
  intro k j he
  by_cases h : k = r
  · subst k
    exact (hlog j (by simp [he.ne.symm]) _ he.symm).symm
  exact hlog k (by simp [h]) _ he

end Gap.Cover
