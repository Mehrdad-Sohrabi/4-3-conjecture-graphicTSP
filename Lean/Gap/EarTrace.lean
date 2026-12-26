import Gap.EarStep

/-! # Ordered ordinary attachment

T is the current unreached set. A trace records actual edge labels,
the steps that introduced them, and every change to the prescribed
bipartitions. The induction can select any component at each stage.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {K T H U : Finset V}
  {side : E → Bool} {F J : Finset E} {R : Rims L} {old new : Requests V E}

def Access (L : Ends V E) (T : Finset V) :=
  ∀ K ⊆ T, K.Nonempty → ∃ e, boundary L K e

def Valid (L : Ends V E) (T : Finset V) (old : Requests V E) :=
  ∀ K ⊆ T, K.Nonempty → Request L K (old K)

variable [Fintype V]

lemma boundary.flip {e : E} (he : boundary L Kᶜ e) : boundary L K e := by
  obtain ⟨i,hi,j,hj,he⟩ := he
  exact ⟨_,not_not.mp (mt mem_compl.mpr hj),_,mem_compl.mp hi,he.symm⟩

lemma request (ha : Access L T) (hR : ∀ x ∈ T, Adequate (R x)) (hk : K ⊆ T)
    (hn : K.Nonempty) : ∃ side, Request L K side := by
  obtain ⟨e,he⟩ := ha K hk hn
  have hd : ∃ d, boundary L K d ∧ d ≠ e := by
    by_contra! hu
    obtain ⟨q,hq,v,hv,he⟩ := he
    have hh : Attached L q Kᶜ := by
      refine ⟨⟨v,mem_compl.mpr hv⟩,by simp [hq],?_⟩
      rintro i hi j hj ⟨_,d,hd⟩
      have hj' : j ∈ K := not_not.mp (mt mem_compl.mpr hj)
      have hei := hu _ ⟨j,hj',i,mem_compl.mp hi,hd.symm⟩
      subst d
      unfold Ends.joins at hd he
      grind
    obtain ⟨a,b,ha,hb,hn⟩ := (hR _ (hk hq)).two _ hh
    exact hn (congrArg _ ((hu _ ha.flip).trans (hu _ hb.flip).symm))
  obtain ⟨d,hd,hne⟩ := hd
  refine ⟨fun k => decide (k = e),?_⟩
  rintro (_|_)
  · exact ⟨d,hd,by simp [hne]⟩
  exact ⟨e,he,by simp⟩

/-- Extend all genuine prescriptions by arbitrary proper splits on the
    remaining nonempty subsets. -/
lemma extend_requests (ha : Access L T) (hR : ∀ x ∈ T, Adequate (R x)) (old : Requests V E) :
    ∃ ask, Valid L T ask ∧ ∀ K, Request L K (old K) → ask K = old K := by
  let ask (H : Finset V) :=
    if Request L H (old H) then old H
    else if h : H ⊆ T ∧ H.Nonempty then (request ha hR h.1 h.2).choose else old H
  refine ⟨ask,?_,fun K h => by simp [ask,h]⟩
  intro K hk hn
  by_cases hr : Request L K (old K)
  · simp [ask,hr]
  simp only [ask,ite_eq_right hr,dite_eq_left (show K ⊆ T ∧ K.Nonempty from ⟨hk,hn⟩)]
  exact (request ha hR hk hn).choose_spec

lemma Private.sub_compl (h : Private (graph L) Tᶜ K) : K ⊆ T :=
  fun i hi => not_not.mp (mt mem_compl.mpr (h.outside i hi))

lemma Within.enlarge (hw : Within L K U F) (hsub : U ⊆ K) (hk : Private (graph L) Tᶜ K) :
    Within L T U F := by
  intro e he
  obtain ⟨i,hi,j,hj,ha⟩ := hw _ he
  refine ⟨_,hi,_,?_,ha⟩
  rcases hj with hj|hj
  · exact .inl hj
  have him := hsub hi
  exact .inr (mem_compl.mp ((hk.closed _ him _
      ⟨ne_of_mem_of_not_mem him hj,e,ha⟩).resolve_right hj))

variable [Fintype E]

inductive Trace (R : Rims L) : Finset V → Requests V E → Finset E → Prop
  | done (old : Requests V E) : Trace R ∅ old ∅
  | next {T K U : Finset V} {F J : Finset E} {old new : Requests V E}
      (component : Private (graph L) Tᶜ K)
      (first : Step R K U F old new)
      (rest : Trace R (T \ U) new J) : Trace R T old (F ∪ J)

theorem trace (hl : ∀ e, L.a e ≠ L.b e) (hr : Valid L T old)
    (hR : ∀ x ∈ T, Adequate (R x)) : ∃ F, Trace R T old F := by
  induction T using Finset.strongInductionOn generalizing old with
  | _ T ih =>
    rcases eq_empty_or_nonempty T with h|⟨i,hi⟩
    · subst T
      exact ⟨_,.done _⟩
    obtain ⟨K,hi',hk⟩ := component (A:=Tᶜ) (x:=i) (by simp [hi]) (graph L)
    obtain ⟨U,F,new,hs⟩ := step hl hk.conn (hr _ hk.sub_compl ⟨i,hi'⟩)
      (fun _ h => hR _ (hk.sub_compl h))
    have hlt : T \ U ⊂ T := by
      obtain ⟨u,hu⟩ := hs.progress
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hk.sub_compl (hs.sub hu)))).2 hu⟩
    have hv : Valid L (T \ U) new := by
      intro H hh hn
      rcases hs.updates H with he|hh'
      · rw [← he]
        exact hr _ (hh.trans sdiff_subset) hn
      exact hh'.2
    obtain ⟨J,hJ⟩ := ih _ hlt hv (fun _ h => hR _ (mem_sdiff.mp h).1)
    exact ⟨_,.next hk hs hJ⟩

end Gap.Ear
