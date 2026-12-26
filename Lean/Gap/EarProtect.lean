import Gap.EarPrepare

/-! # Mixed ear systems with protected plain centers

If a neighbor of a plain center is still unreached when it is targeted,
its component supplies a path from an incoming label back to an exit.
Only strict local maxima of the final rank can need a plain surcharge.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Labelled Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {T : Finset C.Piece}
  {B F : Finset (Edge C.packing G)}
  {old : Requests C.Piece (Edge C.packing G)}

theorem Following.assign (hg : TwoConnected G)
    (h : Following Contraction.Plain C.mixed T old B)
    (hp : Prior C.exterior T F) (H : noBridge (startF C.exterior F) (stopF C.exterior F))
    (hs : B ⊆ F) (init : C.Piece → ℕ) :
    ∃ r : C.Piece → ℕ, (∀ i ∉ T, r i = init i) ∧ Timed C.mixed F r T old B ∧
      ((placed C F H r).Control T B → (placed C F H r).Protected T) := by
  induction h generalizing init with
  | done => exact ⟨init,fun _ _ => rfl,.done _,by simp [Wiring.Protected]⟩
  | @next T K U B J old new hk he hw h ih =>
    change Wiring.freshUnion B J ⊆ F at hs
    rw [Wiring.freshUnion_eq] at hs
    have hb := subset_union_left.trans hs
    have hj := subset_union_right.trans hs
    obtain ⟨g,hg⟩ := hw.prepare hg hk he hp H h.trace hb hj
    let m := univ.sup init + 1
    let f (i) := if i ∈ U then m + g i else init i
    obtain ⟨r,hr,ht,hw'⟩ := ih (hp.advance hk he hb) hj f
    have hi (i) (h : i ∉ T) : r i = init i := by
      rw [hr _ (by simp [h])]
      exact ite_eq_right (mt (fun hm => hk.sub_compl (he.sub hm)) h)
    have hu (i) (h : i ∈ U) : r i = m + g i := by
      rw [hr _ (by simp [h])]
      exact ite_eq_left h
    have prior (i) (h : i ∈ U) (j) (hj : j ∉ T) : r j < r i := by
      rw [hu _ h,hi _ hj]
      have hj' : init j ≤ univ.sup init := le_sup (s:=univ) (f:=init) (mem_univ j)
      unfold m
      omega
    obtain ⟨h₁,h₂⟩ := hg r (fun i h j hj => by simp [hu i h,hu j hj]) prior ht
    refine ⟨r,hi,.next hk he h₁ prior (Trace.disjoint hk he h.trace) ht,?_⟩
    intro hc x hx hx'
    change (placed C F H r).Control T (Wiring.freshUnion B J) at hc
    rw [Wiring.freshUnion_eq] at hc
    obtain ⟨hu,hj⟩ := (placed C F H r).control_step hc hk he ht
    by_cases hm : x ∈ U
    · exact h₂ hu _ hm hx'
    exact hw' hj _ (mem_sdiff.mpr ⟨hx,hm⟩) hx'

end Gap.Ear

namespace Gap.Cover
open Finset Ear Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)

theorem protected_mixed (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece) :
    ∃ X : Wiring C.packing G, X.Protected ({r}ᶜ) ∧
      ∃ old, Timed C.mixed X.labels X.rank ({r}ᶜ) old X.labels := by
  have h : Earlier C.exterior ({r}ᶜ) ∅ := by
    refine ⟨⟨r,by simp⟩,by simp,?_,?_⟩
    · intro c hc i hi j hj
      simp only [mem_compl,not_not,mem_singleton] at hi hj
      rw [hi,hj]
    intro _ e
    exact (notMem_empty _ e.property).elim
  have hR (x : C.Piece) (hx : x ∈ ({r} : Finset C.Piece)ᶜ) : Adequate (C.mixed x) :=
    C.mixed_adequate hg hn (r:=r) (by simpa using hx)
  obtain ⟨old,hr,_⟩ := extend_requests (host_access (hg.connected hn) h.root) hR (fun _ _ => false)
  obtain ⟨F,hF⟩ := follow Contraction.loopless hr hR (fun _ hk => C.mixed_plain hk)
  have H := h.bridgeless hF.trace.solid (empty_subset F) Subset.rfl
  obtain ⟨f,_,ht,hp⟩ := hF.assign hg (h.prior (empty_subset F)) H Subset.rfl (fun _ => 0)
  exact ⟨placed C F H f,hp ⟨Subset.rfl,fun d _ => d.property⟩,old,ht⟩

theorem protected_system (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece) :
    ∃ X : Wiring C.packing G, X.System r ∧ X.Protected ({r}ᶜ) := by
  obtain ⟨X,hp,old,ht⟩ := C.protected_mixed hg hn r
  exact ⟨X,⟨X.root_empty ht,X.timed_classified ht ⟨Subset.rfl,fun d _ => d.property⟩⟩,hp⟩

end Gap.Cover
