import Gap.EarLayerGroups

/-! # Blockwise pruning and ear attachment in an arbitrary cover -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece)

include hg hn in
theorem layered :
    ∃ X : Wiring C.packing G, X.outs r = ∅ ∧ X.GoodGroup ({r}ᶜ) := by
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
  obtain ⟨old,hr,_⟩ := extend_requests (host_access (hg.connected hn) hp.root) hR (fun _ _ => false)
  have hforest : Forest.Acyclic (V:=C.Piece) (prescribed C.packing) := by
    convert Contraction.forest C.packing using 1
  obtain ⟨F,hF⟩ := Layer.run (V:=C.Piece) hs hforest
    (A:=C.mandatory) (fun i j he => .inr ⟨j,he⟩)
    (Roots.first (V:=C.Piece) _ _ hs r) Contraction.loopless hr hR
  have H := hp.bridgeless hF.solid (empty_subset F) Subset.rfl
  obtain ⟨f,_,ht⟩ := hF.numbering Contraction.loopless (hp.prior (empty_subset F)) Subset.rfl (fun _ => 0)
  let X := placed C F H f
  refine ⟨X,?_,X.ordered_group ht ⟨Subset.rfl,fun d _ => d.property⟩
    (hp.prior (empty_subset F)) hp.root⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨d,_,hd⟩ := X.outgoing_label _ he
  have hx : part C.packing (X.stop d) ≠ r := fun h => X.unequal d (hd.trans h.symm)
  exact (X.lower d).not_gt (ht.above _ (by simp [hx]) _ (by simp [hd]))

end Gap.Cover
