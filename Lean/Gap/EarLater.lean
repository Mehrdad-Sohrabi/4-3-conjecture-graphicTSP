import Gap.EarWatch

/-! # A later component supplies a bypass at a noncut center -/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] {L : Ends V E}
  {K T H U D : Finset V} {q : ↥D} {B J F : Finset E}
  {R : Rims L} {old new : Requests V E} {side : E → Bool}

namespace Course
variable (C : Course L K D side q)

lemma head_early (hk : Private (graph L) Tᶜ K) (i) (h : C.head i ∉ K) :
    C.head i ∉ T :=
  mem_compl.mp ((hk.closed _ (C.sub (C.used_sub (C.tail_mem i))) _
    ⟨ne_of_mem_of_not_mem (C.sub (C.used_sub (C.tail_mem i))) h,_,C.joins i⟩).resolve_right h)

lemma bypass (hk : Private (graph L) Tᶜ K) (hp : Prior L T F) (hs : C.labels ⊆ F)
    (c : V → Prop) (hc : ∀ e ∈ F, L.a e ≠ q.val → L.b e ≠ q.val → Same L c e) :
    ∀ x ∉ T \ C.used, x ≠ q.val → ∀ i, c x ↔ c (C.head i) := by
  have ho := hp q.val (hk.sub_compl (C.sub q.property)) c hc
  obtain ⟨k,hk',_⟩ := C.net.contacts true
  have hy := (C.head_none _).mp hk'
  have hy' := C.head_early hk _ hy
  let g (x) := if x ∈ K then c x else c (C.head k)
  have color (l) : g (C.head l) ↔ c (C.head l) := by
    by_cases h : C.head l ∈ K
    · simp [g,h]
    simp only [g,ite_eq_right h]
    exact ho _ hy' _ (C.head_early hk _ h)
  have same (l) (hl : C.tail l ≠ q.val) : c (C.tail l) ↔ c (C.head l) := by
    have he := C.joins l
    have hh := C.head_ne l
    apply (same_iff he _).mp
    apply hc _ (hs (C.edge_mem l)) <;> unfold Ends.joins at he <;> grind
  have hg : ∀ l, c (C.head l) ↔ c (C.head k) := by
    have hx := C.outside g _ hy (by intro u hu v hv; simp [g,hu,hv]) (by
      intro l hl
      refine (same_iff (C.joins l) g).mpr ?_
      have ht : g (C.tail l) ↔ c (C.tail l) := by simp [g,C.sub (C.used_sub (C.tail_mem l))]
      exact ht.trans ((same _ hl).trans (color _).symm))
    exact fun l => (color _).symm.trans ((hx l).trans (color _))
  intro x hx hn i
  refine Iff.trans ?_ (hg i).symm
  by_cases ht : x ∈ T
  · have hm : x ∈ C.used := by simpa [ht] using hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hm
    exact (same l hn).trans (hg _)
  exact ho _ ht _ hy'

lemma branch_sub (hk : Private (graph L) Tᶜ K)
    (hh : Private (graph L) (T \ C.used)ᶜ H)
    (hx : ∃ x ∈ H, (graph L).Adj x q.val) : H ⊆ K := by
  obtain ⟨x,hx,he⟩ := hx
  have hsub : H ⊆ T := hh.sub_compl.trans sdiff_subset
  have hx' : x ∈ K := (hk.closed _ (C.sub q.property) _ he.symm).resolve_left
    (fun h => mem_compl.mp h (hsub hx))
  intro y hy
  by_contra hn
  obtain ⟨i,_,hi,j,hj,hj',hij⟩ := hh.conn K ⟨x,hx,hx'⟩ ⟨y,hy,hn⟩
  exact mem_compl.mp ((hk.closed i hi _ hij).resolve_right hj') (hsub hj)

lemma ask_at (hk : Private (graph L) Tᶜ K)
    (hh : Private (graph L) (T \ C.used)ᶜ H)
    (hx : ∃ x ∈ H, (graph L).Adj x q.val)
    (hn : Contraction.Noncut (graph L) q.val) : Request L H (atCenter L q.val) := by
  have hs := C.branch_sub hk hh hx
  obtain ⟨x,hx,hx'⟩ := hx
  have hq : q.val ∉ H := fun h => (mem_sdiff.mp (hh.sub_compl h)).2 C.center
  obtain ⟨k,hk',_⟩ := C.net.contacts true
  have hy := (C.head_none _).mp hk'
  obtain ⟨i,hi,j,hj,hne,_,d,hd⟩ := hn H hq ⟨x,hx⟩
    ⟨_,fun h => hy (hs h),C.head_ne k⟩
  obtain ⟨_,e,he⟩ := hx'
  rintro (_|_)
  · refine ⟨d,⟨_,hi,_,hj,hd⟩,decide_eq_false ?_⟩
    have hne' := ne_of_mem_of_not_mem hi hq
    unfold Ends.joins at hd
    grind
  refine ⟨e,⟨_,hx,_,hq,he⟩,decide_eq_true ?_⟩
  unfold Ends.joins at he
  grind

variable [Fintype E]

lemma later (hk : Private (graph L) Tᶜ K) (hp : Prior L T F) (hs : C.labels ⊆ F)
    (hw : Watching L q.val K new) (hn : Contraction.Noncut (graph L) q.val)
    (h : Trace R (T \ C.used) new J) (hj : J ⊆ F)
    (hx : ∃ x ∈ T \ C.used, (graph L).Adj x q.val) :
    ∃ e ∈ J, ∃ i ∈ T \ C.used, L.joins e i q.val ∧
      ∀ c : V → Prop, (∀ d ∈ F, L.a d ≠ q.val → L.b d ≠ q.val → Same L c d) →
        ∀ l, c i ↔ c (C.head l) := by
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨H,hH,hh⟩ := component (A:=(T \ C.used)ᶜ) (x:=x) (by simp [hx]) (graph L)
  have htouch : ∃ x ∈ H, (graph L).Adj x q.val := ⟨x,hH,hx'⟩
  have hr := h.route hh ⟨x,hH⟩
  rw [hw H (C.branch_sub hk hh htouch) (C.ask_at hk hh htouch hn)] at hr
  obtain ⟨e,he,d,hd,het,hdf,i,hi,j,hj',u,hu,v,hv,hei,hdj,hc⟩ := hr
  have hq : q.val ∉ H := fun h => (mem_sdiff.mp (hh.sub_compl h)).2 C.center
  have he' := of_decide_eq_true het
  have hd' := of_decide_eq_false hdf
  have hi' := ne_of_mem_of_not_mem hi hq
  have hu' : u = q.val := by unfold Ends.joins at hei; grind
  subst u
  have hv' : v ≠ q.val := by unfold Ends.joins at hdj; grind
  have hjq := ne_of_mem_of_not_mem hj' hq
  have hv'' := mem_compl.mp ((hh.closed _ hj' _
    ⟨ne_of_mem_of_not_mem hj' hv,d,hdj⟩).resolve_right hv)
  refine ⟨e,he,_,hh.sub_compl hi,hei,?_⟩
  intro c ht l
  have hcol := hc c (fun a ha ha' hb' => ht a (hj ha) (ne_of_mem_of_not_mem ha' hq)
    (ne_of_mem_of_not_mem hb' hq))
  have hcol' : c j ↔ c v := by
    apply (same_iff hdj _).mp
    apply ht d (hj hd) <;> unfold Ends.joins at hdj <;> grind
  exact hcol.trans (hcol'.trans (C.bypass hk hp hs c ht v hv'' hv' l))

end Course
end Gap.Ear
