import Gap.EarLayerOutside

/-! # A single block step, using a pruned tree or an ear -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {L : Ends V E}
  {K T H U D : Finset V} {side : E → Bool} {F J B : Finset E}
  {R : Rims L} {old new : Requests V E} {q : ↥D} {A : V → Prop}
  {M : SimpleGraph V} {f : V → V}


inductive Action (M : SimpleGraph V) (A : V → Prop) (R : Rims L) (K : Finset V)
    (old new : Requests V E) : Finset V → Finset E → Prop
  | ear {U : Finset V} {B : Finset E} (h : Step R K U B old new) (ha : ∀ i ∈ U, ¬ A i) : Action M A R K old new U B
  | tree {D : Finset V} {r : V} {W J : Type} [Fintype W] [Fintype J] {P : Plan L K D (old K) A M r}
      (Y : Frame P W J) (hD : D ⊆ K) : Action M A R K old new Y.used Y.labels

structure Stage (M : SimpleGraph V) (A : V → Prop) (R : Rims L) (K U : Finset V)
    (F : Finset E) (old new : Requests V E) : Prop where
  progress : U.Nonempty
  sub : U ⊆ K
  within : Within L K U F
  solid : Solid L K U F
  route : RouteOut L K (old K) F
  updates : Updates L K old new
  action : Action M A R K old new U F

theorem clean (h : Block L K D f) (hl : ∀ e, L.a e ≠ L.b e) (hk : Cohesive (graph L) K)
    (hr : Request L K (old K)) (hR : ∀ x ∈ K, Adequate (R x)) :
    ∃ U F new, Step R K U F old new ∧ U ⊆ D := by
  by_cases hc : ∃ q : ↥D, Lucky K D q (R q.val)
  · obtain ⟨q,hc⟩ := hc
    obtain ⟨C,new,hu,hs⟩ := lucky_turn h hk hl hr (R q.val) (hR _ (h.sub q.property)) hc old
    exact ⟨_,_,new,⟨⟨_,C.center⟩,C.used_sub.trans h.sub,C.within,C.solid,C.route,hu,.one C hs⟩,C.used_sub⟩
  obtain ⟨rfl,ht⟩ := unlucky h R hc
  by_cases hn : 1 < D.card
  · obtain ⟨q,C,hh⟩ := twin_turn h hk hl hr R ht hn
    exact ⟨_,_,old,⟨⟨_,C.center⟩,C.used_sub,C.within,C.solid,C.route,no_updates _ _ _,.two C hh⟩,C.used_sub⟩
  have hp : 0 < D.card := by
    obtain ⟨_,⟨i,hi,_⟩,_⟩ := hr true
    exact card_pos.mpr ⟨_,hi⟩
  obtain ⟨q,rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
  have hq := ht q (mem_singleton_self _)
  obtain ⟨F,hf,hw,hs,hh⟩ := spokes hl hr (R q) hq
  exact ⟨_,_,old,⟨singleton_nonempty _,Subset.rfl,hw,hs,hh,no_updates _ _ _,.three rfl hq hf⟩,Subset.rfl⟩


theorem stage (hl : ∀ e, L.a e ≠ L.b e) (hm : M ≤ graph L) (ha : Forest.Acyclic M)
    (hA : ∀ i j, M.Adj i j → A i)
    (hk : Private (graph L) Tᶜ K) (hr : Request L K (old K))
    (hR : ∀ x ∈ K, Adequate (R x)) (ht : Roots L M T) :
    ∃ U F new, Stage M A R K U F old new ∧ Roots L M (T \ U) := by
  obtain ⟨D,f,h⟩ := block L K
  by_cases hm' : ∃ x : ↥D, A x.val
  · obtain ⟨z,hz⟩ := hm'
    obtain ⟨r,hr'⟩ := ht K hk
    obtain ⟨P⟩ := grow h hk.conn hl hr hr' hm ha hA z hz
    obtain ⟨W,J,instW,instJ,⟨Y⟩⟩ := Layer.select h hk.conn hl hr P
    exact ⟨_,_,old,⟨Y.progress,Y.used_sub.trans h.sub,Y.within,Y.solid h.sub,Y.route h.sub,
      no_updates _ _ _,.tree Y h.sub⟩,ht.after hm hk h.toCollapse Y.used_sub
        (fun i hi j he => Y.mandatory ⟨i,hi⟩ (hA i j he))⟩
  obtain ⟨U,B,new,hs,hu⟩ := clean (R:=R) h hl hk.conn hr hR
  have hn (i) (hi : i ∈ D) : ¬ A i := fun h => hm' ⟨⟨i,hi⟩,h⟩
  exact ⟨_,_,new,⟨hs.progress,hs.sub,hs.within,hs.solid,hs.route,hs.updates,
    .ear hs (fun i hi => hn i (hu hi))⟩,ht.after hm hk h.toCollapse hu
      (fun i hi j he => (hn i hi (hA i j he)).elim)⟩

inductive Run (M : SimpleGraph V) (A : V → Prop) (R : Rims L) : Finset V → Requests V E → Finset E → Prop
  | done (old : Requests V E) : Run M A R ∅ old ∅
  | next {T K U : Finset V} {F J : Finset E} {old new : Requests V E}
      (component : Private (graph L) Tᶜ K)
      (first : Stage M A R K U F old new)
      (rest : Run M A R (T \ U) new J) : Run M A R T old (F ∪ J)

theorem run (hm : M ≤ graph L) (ha : Forest.Acyclic M) (hA : ∀ i j, M.Adj i j → A i)
    (ht : Roots L M T) (hl : ∀ e, L.a e ≠ L.b e) (hr : Valid L T old)
    (hR : ∀ x ∈ T, Adequate (R x)) : ∃ F, Run M A R T old F := by
  induction T using Finset.strongInductionOn generalizing old with
  | _ T ih =>
    rcases eq_empty_or_nonempty T with h|⟨i,hi⟩
    · subst T
      exact ⟨_,.done _⟩
    obtain ⟨K,hi',hk⟩ := component (A:=Tᶜ) (x:=i) (by simp [hi]) (graph L)
    obtain ⟨U,F,new,hs,ht'⟩ := stage hl hm ha hA hk (hr _ hk.sub_compl ⟨i,hi'⟩)
      (fun _ h => hR _ (hk.sub_compl h)) ht
    have hlt : T \ U ⊂ T := by
      obtain ⟨u,hu⟩ := hs.progress
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hk.sub_compl (hs.sub hu)))).2 hu⟩
    have hv : Valid L (T \ U) new := by
      intro H hh hn
      rcases hs.updates H with he|hh'
      · rw [← he]
        exact hr _ (hh.trans sdiff_subset) hn
      exact hh'.2
    obtain ⟨J,hJ⟩ := ih _ hlt ht' hv (fun _ h => hR _ (mem_sdiff.mp h).1)
    exact ⟨_,.next hk hs hJ⟩

end Gap.Ear.Layer
