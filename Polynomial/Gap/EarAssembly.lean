import Gap.EarTrace

/-! # Composition of ordinary ears

The chosen set is connected after deleting any label, relative to
the reached set. Side requests are realized inside the branch they
were made for. Labels used by consecutive steps are disjoint.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {K T H U : Finset V}
  {side : E → Bool} {F J : Finset E} {R : Rims L} {old new : Requests V E}

omit [DecidableEq V] in
lemma RouteOut.mono (h : RouteOut L K side F) (hs : F ⊆ J) : RouteOut L K side J := by
  obtain ⟨e,he,d,hd,ha,hb,i,hi,j,hj,u,hu,v,hv,he',hd',hc⟩ := h
  exact ⟨_,hs he,_,hs hd,ha,hb,_,hi,_,hj,_,hu,_,hv,he',hd',
    fun c h => hc c fun _ he => h _ (hs he)⟩

lemma Solid.enlarge (hs : Solid L K U F) (hw : Within L T U F)
    (hu : U ⊆ K) (hk : K ⊆ T) : Solid L T U F := by
  intro c d ho hc x hx y hy
  let g (i : V) := if i ∈ K then c i else c y
  have hh (i : V) (hi : i ∈ U ∨ i ∉ T) : g i ↔ c i := by
    rcases hi with hi|hi
    · simp [g,hu hi]
    have hn : i ∉ K := mt (fun h => hk h) hi
    simp only [g,ite_eq_right hn]
    exact ho _ hy _ hi
  have hg : ∀ e ∈ F, e ≠ d → Same L g e := by
    intro e he hd
    obtain ⟨i,hi,j,hj,he'⟩ := hw _ he
    exact (same_iff he' g).mpr ((hh _ (.inl hi)).trans
      (((same_iff he' c).mp (hc _ he hd)).trans (hh _ hj).symm))
  exact (hh _ (.inl hx)).symm.trans ((hs g d (by intro i hi j hj; simp [g, hi, hj]) hg x hx y
    (mt (fun h => hk h) hy)).trans (hh _ (.inr hy)))

lemma Solid.append (hs : Solid L T U F) (_hu : U ⊆ T)
    (hj : Solid L (T \ U) (T \ U) J) : Solid L T T (F ∪ J) := by
  intro c d ho hc x hx y hy
  have keep (i) (hi : i ∉ T \ U) : c i ↔ c y := by
    by_cases hi' : i ∈ U
    · exact hs c d ho (fun e he => hc e (mem_union_left _ he)) _ hi' _ hy
    exact ho _ (fun hm => hi (mem_sdiff.mpr ⟨hm,hi'⟩)) _ hy
  by_cases hu' : x ∈ U
  · exact keep _ (by simp [hu'])
  exact hj c d (fun _ hi _ hj => (keep _ hi).trans (keep _ hj).symm)
    (fun e he => hc e (mem_union_right _ he)) _ (mem_sdiff.mpr ⟨hx,hu'⟩) _ (by simp [hy])

variable [Fintype V] [Fintype E]

namespace Trace

lemma solid (h : Trace R T old F) : Solid L T T F := by
  induction h with
  | done => intro _ _ _ _ x hx; simp at hx
  | next hk hs _ ih =>
    exact (hs.solid.enlarge (hs.within.enlarge hs.sub hk) hs.sub hk.sub_compl).append
      (hs.sub.trans hk.sub_compl) ih

lemma incident (h : Trace R T old F) (e : E) (he : e ∈ F) : L.a e ∈ T ∨ L.b e ∈ T := by
  induction h with
  | done => simp at he
  | next hk hs _ ih =>
    rcases mem_union.mp he with he|he
    · obtain ⟨i,hi,j,_,ha⟩ := hs.within _ he
      have hi' := hk.sub_compl (hs.sub hi)
      unfold Ends.joins at ha
      grind
    exact (ih he).imp (fun h => (mem_sdiff.mp h).1) (fun h => (mem_sdiff.mp h).1)

lemma disjoint (hk : Private (graph L) Tᶜ K) (hs : Step R K U F old new)
    (h : Trace R (T \ U) new J) : Disjoint F J := by
  refine disjoint_left.mpr ?_
  intro e he hj
  obtain ⟨i,hi,j,hj',ha⟩ := hs.within.enlarge hs.sub hk e he
  have hn := h.incident _ hj
  simp only [mem_sdiff] at hn
  unfold Ends.joins at ha
  grind

lemma route (h : Trace R T old F) (hh : Private (graph L) Tᶜ H) (hn : H.Nonempty) :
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
    (ht : K ⊆ T) (h : Trace R (T \ C.used) new J) (hh : hanging L K D q.val H) :
    RouteOut L H (new H) J := by
  refine h.route ?_ hh.2.2
  refine hh.2.1.enlarge (singleton_subset_iff.mpr (by simp [C.center])) (disjoint_left.mpr ?_)
  intro x hx ho
  obtain ⟨hx',hxd⟩ := mem_sdiff.mp (hh.1 hx)
  exact mem_compl.mp ho (mem_sdiff.mpr ⟨ht hx',mt (fun h => C.used_sub h) hxd⟩)

end Trace

/-- The simultaneous, ordered, labelled ear decomposition. Each
    prescribed nontrivial split gets the requested route. -/
theorem ordinary (hl : ∀ e, L.a e ≠ L.b e) (ha : Access L T)
    (hR : ∀ x ∈ T, Adequate (R x)) (ask : Requests V E) :
    ∃ old F, Trace R T old F ∧ Solid L T T F ∧
    (∀ e ∈ F, L.a e ∈ T ∨ L.b e ∈ T) ∧
    ∀ K, Private (graph L) Tᶜ K → Request L K (ask K) → RouteOut L K (ask K) F := by
  obtain ⟨old,ho,he⟩ := extend_requests ha hR ask
  obtain ⟨F,h⟩ := trace hl ho hR
  refine ⟨old,F,h,h.solid,h.incident,?_⟩
  intro K hk hr
  obtain ⟨_,⟨x,hx,_⟩,_⟩ := hr true
  rw [← he K hr]
  exact h.route hk ⟨_,hx⟩

end Gap.Ear
