import Gap.EarSproutTrigger

/-! # Combining ordinary ear steps with augmented blocks -/
noncomputable section
namespace Gap.Ear.Sprout
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] {L : Ends V E}
  {K T H U D : Finset V} {side : E → Bool} {F J B : Finset E}
  {R : Rims L} {old new : Requests V E} {q : ↥D} {A : V → Prop}
  {M : SimpleGraph V} {f : V → V}


structure Stage (L : Ends V E) (K U : Finset V)
    (F : Finset E) (old new : Requests V E) : Prop where
  progress : U.Nonempty
  sub : U ⊆ K
  within : Within L K U F
  solid : Solid L K U F
  route : RouteOut L K (old K) F
  updates : Updates L K old new


inductive Run (L : Ends V E) : Finset V → Requests V E → Finset E → Prop
  | done (old : Requests V E) : Run L ∅ old ∅
  | next {T K U : Finset V} {F J : Finset E} {old new : Requests V E}
      (component : Private (graph L) Tᶜ K)
      (first : Stage L K U F old new)
      (rest : Run L (T \ U) new J) : Run L T old (F ∪ J)

namespace Run

lemma solid (h : Run L T old F) : Solid L T T F := by
  induction h with
  | done => intro _ _ _ _ x hx; simp at hx
  | next hk hs _ ih =>
    exact (hs.solid.enlarge (hs.within.enlarge hs.sub hk) hs.sub hk.sub_compl).append
      (hs.sub.trans hk.sub_compl) ih

lemma incident (h : Run L T old F) (e : E) (he : e ∈ F) : L.a e ∈ T ∨ L.b e ∈ T := by
  induction h with
  | done => simp at he
  | next hk hs _ ih =>
    rcases mem_union.mp he with he|he
    · obtain ⟨i,hi,j,_,ha⟩ := hs.within _ he
      have hi' := hk.sub_compl (hs.sub hi)
      unfold Ends.joins at ha
      grind
    exact (ih he).imp (fun h => (mem_sdiff.mp h).1) (fun h => (mem_sdiff.mp h).1)

lemma disjoint (hk : Private (graph L) Tᶜ K) (hs : Stage L K U F old new)
    (h : Run L (T \ U) new J) : Disjoint F J := by
  refine disjoint_left.mpr ?_
  intro e he hj
  obtain ⟨i,hi,j,hj',ha⟩ := hs.within.enlarge hs.sub hk e he
  have hn := h.incident _ hj
  simp only [mem_sdiff] at hn
  unfold Ends.joins at ha
  grind

lemma route (h : Run L T old F) (hh : Private (graph L) Tᶜ H) (hn : H.Nonempty) :
    RouteOut L H (old H) F := by
  induction h with
  | done =>
    obtain ⟨x,hx⟩ := hn
    have := hh.sub_compl hx
    contradiction
  | @next T K U F J old new hk hs _ ih =>
    by_cases he : K = H
    · subst H
      exact hs.route.mono subset_union_left
    have hd : Disjoint H K :=
      disjoint_left.mpr fun _ hi hj => he (hk.same hh hj hi)
    have hh' : Private (graph L) (T \ U)ᶜ H := by
      refine hh.enlarge (compl_le_compl sdiff_subset) (disjoint_left.mpr ?_)
      intro x hx ho
      exact (mem_compl.mp ho) (mem_sdiff.mpr ⟨hh.sub_compl hx,
        fun hu => disjoint_left.mp hd hx (hs.sub hu)⟩)
    have hsame : old H = new H := by
      rcases hs.updates H with h|h
      · exact h
      obtain ⟨x,hx⟩ := hn
      exact (disjoint_left.mp hd hx (h.1 hx)).elim
    rw [hsame]
    exact (ih hh').mono subset_union_right

/-- At a private prescription the new request will be met within that
    component using only later labels. -/
lemma private_route {D : Finset V} {q : ↥D} (C : Course L K D (old K) q)
    (ht : K ⊆ T) (h : Run L (T \ C.used) new J) (hh : hanging L K D q.val H) :
    RouteOut L H (new H) J := by
  refine h.route ?_ hh.2.2
  refine hh.2.1.enlarge (singleton_subset_iff.mpr (by simp [C.center])) (disjoint_left.mpr ?_)
  intro x hx ho
  obtain ⟨hx',hxd⟩ := mem_sdiff.mp (hh.1 hx)
  exact mem_compl.mp ho (mem_sdiff.mpr ⟨ht hx',mt (fun h => C.used_sub h) hxd⟩)

end Run

lemma advance (hp : Prior L T F) (hk : Private (graph L) Tᶜ K)
    (hs : Stage L K U B old new) (hb : B ⊆ F) : Prior L (T \ U) F := by
  intro x hx c hc i hi j hj
  have ho := hp _ (mem_sdiff.mp hx).1 c hc
  have hw := hs.within.enlarge hs.sub hk
  have hh := hs.solid.enlarge hw hs.sub hk.sub_compl
  obtain ⟨d,_,_,_,_,_,u,hu,_,_,y,hy,_,_,ha,_⟩ := hs.route
  have ht : y ∉ T := mem_compl.mp ((hk.closed _ hu _
    ⟨ne_of_mem_of_not_mem hu hy,d,ha⟩).resolve_right hy)
  have agree (v) (hv : v ∉ T \ U) : c v ↔ c y := by
    by_cases hm : v ∈ T
    · refine hh c d ho ?_ v (Classical.byContradiction fun hn => hv (mem_sdiff.mpr ⟨hm,hn⟩)) _ ht
      intro e he _
      have h := hw.early he
      exact hc _ (hb he) (ne_of_mem_of_not_mem hx h.1).symm (ne_of_mem_of_not_mem hx h.2).symm
    exact ho _ hm _ ht
  exact (agree i hi).trans (agree j hj).symm


end Gap.Ear.Sprout
