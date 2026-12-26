import Gap.EarLayerStages

/-! # Composition of trunk steps and ordinary ear steps -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {L : Ends V E}
  {K T H U D : Finset V} {side : E → Bool} {F J B : Finset E}
  {R : Rims L} {old new : Requests V E} {q : ↥D} {A : V → Prop}
  {M : SimpleGraph V} {f : V → V}

namespace Run

lemma solid (h : Run M A R T old F) : Solid L T T F := by
  induction h with
  | done => intro _ _ _ _ x hx; simp at hx
  | next hk hs _ ih =>
    exact (hs.solid.enlarge (hs.within.enlarge hs.sub hk) hs.sub hk.sub_compl).append
      (hs.sub.trans hk.sub_compl) ih

lemma incident (h : Run M A R T old F) (e : E) (he : e ∈ F) : L.a e ∈ T ∨ L.b e ∈ T := by
  induction h with
  | done => simp at he
  | next hk hs _ ih =>
    rcases mem_union.mp he with he|he
    · obtain ⟨i,hi,j,_,ha⟩ := hs.within _ he
      have hi' := hk.sub_compl (hs.sub hi)
      unfold Ends.joins at ha
      grind
    exact (ih he).imp (fun h => (mem_sdiff.mp h).1) (fun h => (mem_sdiff.mp h).1)

lemma disjoint (hk : Private (graph L) Tᶜ K) (hs : Stage M A R K U F old new)
    (h : Run M A R (T \ U) new J) : Disjoint F J := by
  refine disjoint_left.mpr ?_
  intro e he hj
  obtain ⟨i,hi,j,hj',ha⟩ := hs.within.enlarge hs.sub hk e he
  have hn := h.incident _ hj
  simp only [mem_sdiff] at hn
  unfold Ends.joins at ha
  grind

lemma route (h : Run M A R T old F) (hh : Private (graph L) Tᶜ H) (hn : H.Nonempty) :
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
    (ht : K ⊆ T) (h : Run M A R (T \ C.used) new J) (hh : hanging L K D q.val H) :
    RouteOut L H (new H) J := by
  refine h.route ?_ hh.2.2
  refine hh.2.1.enlarge (singleton_subset_iff.mpr (by simp [C.center])) (disjoint_left.mpr ?_)
  intro x hx ho
  obtain ⟨hx',hxd⟩ := mem_sdiff.mp (hh.1 hx)
  exact mem_compl.mp ho (mem_sdiff.mpr ⟨ht hx',mt (fun h => C.used_sub h) hxd⟩)

end Run

lemma advance (hp : Prior L T F) (hk : Private (graph L) Tᶜ K)
    (hs : Stage M A R K U B old new) (hb : B ⊆ F) : Prior L (T \ U) F := by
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

inductive Sorted (M : SimpleGraph V) (A : V → Prop) (R : Rims L) (F : Finset E)
    (K : Finset V) (side : E → Bool) (r : V → ℕ) : Finset V → Finset E → Prop
  | ear {U : Finset V} {B : Finset E}
      (h : Ranked R F K side r U B) (ha : ∀ i ∈ U, ¬ A i) : Sorted M A R F K side r U B
  | tree {D : Finset V} {u : V} {W J : Type} [Fintype W] [Fintype J]
      {P : Plan L K D side A M u} (Y : Frame P W J) (hD : D ⊆ K)
      (hl : ∀ e, r (Y.stop e) < r (Y.start e)) : Sorted M A R F K side r Y.used Y.labels

lemma prepare (hl : ∀ e, L.a e ≠ L.b e)
    (hk : Private (graph L) Tᶜ K) (hs : Stage M A R K U B old new)
    (hp : Prior L T F) (h : Run M A R (T \ U) new J) (hb : B ⊆ F) (hj : J ⊆ F) :
    ∃ g : V → ℕ, ∀ r : V → ℕ, (∀ i ∈ U, ∀ j ∈ U, (r i < r j ↔ g i < g j)) →
      (∀ i ∈ U, ∀ j ∉ T, r j < r i) → Sorted M A R F K (old K) r U B := by
  cases hs.action with
  | tree Y hD =>
    refine ⟨Y.level,?_⟩
    intro r hi ho
    refine .tree Y hD ?_
    intro e
    by_cases hm : Y.stop e ∈ K
    · exact (hi _ (Y.stop_used e hm) _ (Y.start_used e)).mpr (Y.descends e hm)
    exact ho _ (Y.start_used _) _ (Y.early hk hD e hm)
  | ear he ha =>
    have price : Priced R F K (old K) U B := by
      cases he.choice with
      | one C hsingle =>
        obtain ⟨hn,ha⟩ := hsingle
        have ht := C.active hk hp hb _ hn
        refine .one C ⟨hn,ht.1,ht.2,?_⟩
        rcases ha with hc|hc|⟨H,hh,_,t,h₁,h₂,ht⟩
        · exact .inl hc
        · exact .inr (.inl hc)
        exact .inr (.inr ⟨t,h₁,h₂,extra_effective _ hh.attached
          (Run.private_route C hk.sub_compl h hh) hj ht⟩)
      | two C ht => exact .two C ht
      | @three q B he ht hf =>
        subst K
        exact .three rfl ht hf (spokes_active hk hp _ hf hs.within hb hl)
    obtain ⟨g,hg⟩ := price.local_rank
    refine ⟨g,?_⟩
    intro r hs' he'
    refine .ear (hg r hs' ?_) ha
    exact fun i hi j hj hadj =>
      he' _ hi _ (mem_compl.mp ((hk.closed _ (hs.sub hi) _ hadj).resolve_right hj))

end Gap.Ear.Layer
