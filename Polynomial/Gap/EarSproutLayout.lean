import Gap.EarSproutGroup

/-! # A safe pair or a protected pair with a third exit -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)
variable (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece)

include hg hn in
theorem sprouted :
    ∃ X : Wiring C.packing G, X.outs r = ∅ ∧ X.ForestActive ∧ (∀ k, X.LinkedExits k) ∧
      ∃ S ⊆ ({r} : Finset C.Piece)ᶜ, X.Paid S ∧ ∀ k ∉ S, k ≠ r →
        (X.GoodAt k ∧ (¬Contraction.Plain k → (X.outs k).card = 2 → X.Through k ∨ X.Separate k)) ∨
          X.ProtectedTriple k := by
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
  obtain ⟨F,hF⟩ := Sprout.trunk_run (Q:=canExtend C) (V:=C.Piece) C.rail hs hforest
    (A:=Contraction.Plain) (o:=r) (by simp) (hp.prior (empty_subset _))
    (Layer.Parents.first (V:=C.Piece) _ _ r) Contraction.loopless hr hR hp.root ho
  have H := hp.bridgeless hF.run.solid (empty_subset F) Subset.rfl
  obtain ⟨f,_,ht,hlog,hd⟩ := hF.order F (hp.prior (empty_subset F)) Subset.rfl (fun _ => 0)
  let X := placed C F H f
  have h₀ : X.outs r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨d,_,hd⟩ := X.outgoing_label _ he
    have hx : part C.packing (X.stop d) ≠ r := fun h => X.unequal d (hd.trans h.symm)
    exact (X.lower d).not_gt (ht.above _ (by simp [hx]) _ (by simp [hd]))
  have hc : X.Control ({r}ᶜ) X.labels := ⟨Subset.rfl,fun d _ => d.property⟩
  have hl (k j) (he : (prescribed C.packing).Adj k j) :
      Layer.Recorded C.rail C.mixed X.labels X.rank k j := by
    by_cases h : k = r
    · subst k
      exact (hlog j (by simp [he.ne.symm]) _ he.symm).symm
    exact hlog k (by simp [h]) _ he
  obtain ⟨S,hs,hp',hh⟩ := X.ordered_settled r ht hc (hp.prior (empty_subset F)) hp.root hd hl
  exact ⟨X,h₀,X.logged_active hl,
    X.linked_exits (r:=r) (fun i hi => X.ordered_settled_outlet r ht hc i (by simp [hi])) h₀,
    S,hs,hp',fun k hm hn => hh k (by simp [hn]) hm⟩

end Gap.Cover
