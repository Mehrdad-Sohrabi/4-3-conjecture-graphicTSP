import Gap.EarEffective

/-! # Center certificates in the common final network

The induction starts with a connected earlier graph and updates its
connectivity invariant after each ear. In particular the certificates
below refer to the final auxiliary labels, with no recursive premise
about the existence of the third effective site.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {K T H U D : Finset V}
  {side : E → Bool} {F J B : Finset E} {R : Rims L} {old new : Requests V E} {q : ↥D}

lemma Within.early (hw : Within L T U F) {e : E} (he : e ∈ F) :
    L.a e ∉ T \ U ∧ L.b e ∉ T \ U := by
  obtain ⟨i,hi,j,hj,ha⟩ := hw _ he
  simp only [mem_sdiff]
  unfold Ends.joins at ha
  grind

def ReadyOne (F : Finset E) (C : Course L K D side q) (W : Rim L q.val) :=
  let p := W.port C.a.val
  let a := W.port C.b.val
  p ≠ a ∧ Effective F W p ∧ Effective F W a ∧
    (Circle.Close p a ∨ W.chord p a ∨ ∃ t, t ≠ p ∧ t ≠ a ∧ Effective F W t)

variable [Fintype V] [Fintype E]

lemma Prior.advance (hp : Prior L T F) (hk : Private (graph L) Tᶜ K)
    (hs : Step R K U B old new) (hb : B ⊆ F) : Prior L (T \ U) F := by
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

omit [Fintype E] in
lemma spokes_active {x : V} (hk : Private (graph L) Tᶜ {x}) (hp : Prior L T F)
    (W : Rim L x) (hs : Spokes L x W B) (hw : Within L {x} {x} B)
    (hb : B ⊆ F) (hl : ∀ e, L.a e ≠ L.b e) :
    ∀ p ∈ B.image W.port, Effective F W p := by
  have out (e) (he : e ∈ B) : ∃ i ∉ T, L.joins e x i := by
    obtain ⟨u,hu,v,_,hj⟩ := hw _ he
    rw [mem_singleton.mp hu] at hj
    have hn : x ≠ v := by
      have hh := hl e
      unfold Ends.joins at hj
      grind
    exact ⟨v,mem_compl.mp ((hk.closed _ (mem_singleton_self _) _ ⟨hn,e,hj⟩).resolve_right
      (by simpa using hn.symm)),hj⟩
  intro p hm
  obtain ⟨e,he,rfl⟩ := mem_image.mp hm
  obtain ⟨t,ht,ht'⟩ := exists_mem_notMem_of_card_lt_card (s:={W.port e}) (t:=B.image W.port)
    (by rw [card_singleton,hs.2.1]; decide)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
  obtain ⟨i,hi,hei⟩ := out _ he
  obtain ⟨j,hj,hdj⟩ := out _ hd
  refine (effective_pair W (hb he) (hb hd) hei hdj (Ne.symm (mt mem_singleton.mpr ht')) ?_).1
  exact fun c hc => hp x (hk.sub_compl (mem_singleton_self _)) c hc _ hi _ hj

inductive Priced (R : Rims L) (F : Finset E) (K : Finset V) (side : E → Bool) :
    Finset V → Finset E → Prop
  | one {D : Finset V} {q : ↥D} (C : Course L K D side q) (hs : ReadyOne F C (R q.val)) :
      Priced R F K side C.used C.labels
  | two {D : Finset V} {q : ↥D} (C : Course L K D side q) (ht : Twin C R) :
      Priced R F K side C.used C.labels
  | three {q : V} {B : Finset E} (he : K = {q}) (ht : Three (R q)) (hf : Spokes L q (R q) B)
      (ha : ∀ p ∈ B.image (R q).port, Effective F (R q) p) : Priced R F K side K B

inductive Ready (R : Rims L) (F : Finset E) : Finset V → Requests V E → Finset E → Prop
  | done (old : Requests V E) : Ready R F ∅ old ∅
  | next {T K U : Finset V} {B J : Finset E} {old new : Requests V E}
      (component : Private (graph L) Tᶜ K)
      (first : Step R K U B old new)
      (price : Priced R F K (old K) U B)
      (disjoint : Disjoint B J)
      (rest : Ready R F (T \ U) new J) : Ready R F T old (B ∪ J)

theorem Trace.ready (h : Trace R T old J) (hl : ∀ e, L.a e ≠ L.b e)
    (hp : Prior L T F) (hsub : J ⊆ F) : Ready R F T old J := by
  induction h with
  | done => exact .done _
  | @next T K U B J old new hk hs h ih =>
    have hb : B ⊆ F := subset_union_left.trans hsub
    have hj : J ⊆ F := subset_union_right.trans hsub
    refine .next hk hs ?_ (Trace.disjoint hk hs h) (ih (hp.advance hk hs hb) hj)
    cases hs.choice with
    | one C hsingle =>
      obtain ⟨hn,ha⟩ := hsingle
      have ht := C.active hk hp hb _ hn
      refine .one C ⟨hn,ht.1,ht.2,?_⟩
      rcases ha with hc|hc|⟨H,hh,_,t,h₁,h₂,ht⟩
      · exact .inl hc
      · exact .inr (.inl hc)
      exact .inr (.inr ⟨t,h₁,h₂,extra_effective _ hh.attached
        (Trace.private_route C hk.sub_compl h hh) hj ht⟩)
    | two C ht => exact .two C ht
    | @three q B he ht hf =>
      subst K
      exact .three rfl ht hf (spokes_active hk hp _ hf hs.within hb hl)

end Gap.Ear
