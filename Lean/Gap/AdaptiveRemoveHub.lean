import Gap.AdaptiveCutTwo

/-! # Choosing a sink at a spoke while preserving one exit at the contracted vertex -/
noncomputable section
namespace Gap.Adaptive.Cut
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {W : Finset ℕ} {r : ℕ → ℕ} {z c u p q : ℕ} {b : J.Edge}

lemma delete_two (h : Cubic3 J) (v w : ℕ) :
    Together J ((J.verts.toFinset.erase v).erase w) := by
  intro x hx y hy
  by_contra hn
  obtain ⟨U,hu,hne,hy',ht⟩ := separated hx hy hn
  have hs := (erase_subset w _).trans (erase_subset v J.verts.toFinset)
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := h.three U (hu.trans hs) hne
    ⟨y,List.mem_toFinset.mp (hs hy),hy',fun hi => ht y hi hy⟩
  have eq (a) (ha : Touch J U a) : a = v ∨ a = w := by
    by_contra! hh
    exact ht _ ha (mem_erase.mpr ⟨hh.2,mem_erase.mpr ⟨hh.1,List.mem_toFinset.mpr (ha.vert h.wf)⟩⟩)
  have := eq i hi
  have := eq j hj
  have := eq k hk
  grind

abbrev reduced (J : MGraph) (z : ℕ) := J.verts.toFinset.erase z

def extend (J : MGraph) (z : ℕ) (r : ℕ → ℕ) (v : ℕ) :=
  if v = z then (∑ i ∈ reduced J z, r i) + 1 else r v

lemma adjoin (h : Cubic3 J) (hs : SimpleStars J) (hb : Joins b z p)
    (hq : q ∈ reduced J z) (R : Numbered J (reduced J z) id p q r) :
    Numbered J J.verts.toFinset id z q (extend J z r) := by
  obtain ⟨hz,hp,hne⟩ := vertices h.wf hb
  have hz' := List.mem_toFinset.mpr hz
  have high (i) (hi : i ∈ J.verts.toFinset) (hn : i ≠ z) :
      extend J z r i < extend J z r z := by
    have := bound r (show i ∈ reduced J z from mem_erase.mpr ⟨hn,hi⟩)
    simp [extend,hn];omega
  have qne := (mem_erase.mp hq).1
  have eq (v) (hv : v ∈ reduced J z) : extend J z r v = r v :=
    ite_eq_right (mem_erase.mp hv).1
  refine ⟨?_,fun _ hi hn => high _ hi hn,?_,?_⟩
  · intro i hi j hj
    by_cases hin : i = z
    · subst i
      by_cases hjn : j = z
      · simp [hjn]
      exact iff_of_false (high _ hj hjn).ne' (Ne.symm hjn)
    by_cases hjn : j = z
    · subst j
      exact iff_of_false (high _ hi hin).ne hin
    simp only [extend,hin,hjn,ite_false]
    exact R.eq _ (mem_erase.mpr ⟨hin,hi⟩) _ (mem_erase.mpr ⟨hjn,hj⟩)
  · intro i hi hn
    by_cases hin : i = z
    · subst i; exact high q (mem_erase.mp hq).2 qne
    have hi' : i ∈ reduced J z := mem_erase.mpr ⟨hin,hi⟩
    rw [eq _ hq,eq _ hi']
    exact R.low _ hi' hn
  intro v hv hvz hvq _
  have hv' : v ∈ reduced J z := mem_erase.mpr ⟨hvz,hv⟩
  rw [eq _ hv']
  by_cases hvp : v = p
  · subst v
    have hb' := (incident_ends hb p).mpr (.inr rfl)
    have cnt : ((star J p).erase b).card = 2 := by
      rw [card_erase_of_mem (mem_star.mpr hb'),show (star J p).card = 3 from h.cubic _ hp]
    obtain ⟨f,hf⟩ := card_pos.mp (by rw [cnt]; decide : 0 < ((star J p).erase b).card)
    obtain ⟨hn,hf'⟩ := mem_erase.mp hf
    obtain ⟨w,hw⟩ := other_vertex (mem_star.mp hf')
    obtain ⟨_,hw',hnw⟩ := vertices h.wf hw
    have hwz : w ≠ z := by
      intro he;subst w
      exact hn (hs _ _ hne _ _ ((incident_ends hw z).mpr (.inr rfl))
        (mem_star.mp hf') ((incident_ends hb z).mpr (.inl rfl)) hb')
    have hw'' : w ∈ reduced J z := mem_erase.mpr ⟨hwz,List.mem_toFinset.mpr hw'⟩
    refine ⟨⟨w,List.mem_toFinset.mpr hw',f,hw,?_⟩,⟨z,hz',b,Or.symm hb,?_⟩⟩
    · rw [eq _ hw'']; exact R.high _ hw'' hnw.symm
    · rw [← eq _ hv'];exact high _ hv hne.symm
  obtain ⟨⟨i,hi,f,hf,hl⟩,⟨j,hj,g,hg,hh⟩⟩ := R.middle _ hv' hvp hvq (fun _ _ he => he)
  exact ⟨⟨i,(mem_erase.mp hi).2,f,hf,by rw [eq _ hi];exact hl⟩,
    ⟨j,(mem_erase.mp hj).2,g,hg,by rw [eq _ hj];exact hh⟩⟩

lemma extend_at (hu : u ≠ z) (hn : ∀ e : J.Edge, ¬ Joins e u z) (r : ℕ → ℕ) :
    outgoing J (extend J z r) u = outgoing J r u := by
  ext f
  by_cases hi : J.Incident f u
  · obtain ⟨v,hv⟩ := other_vertex hi
    have hvz : v ≠ z := fun he => hn f (he ▸ hv)
    rw [mem_out,mem_out]
    rcases hv with hv|hv <;> simp [rear,hv,extend,hu,hvz]
  have miss (q : ℕ → ℕ) : f ∉ outgoing J q u := fun hh => hi (mem_star.mp (out_le hh))
  simp [miss]

lemma choose_spoke (h : Cubic3 J) (hs : SimpleStars J) (hu : u ∈ J.verts) (hun : u ≠ z)
    (hz : z ∈ J.verts) (hn : ∀ e : J.Edge, ¬ Joins e u z) :
    ∃ q, ∃ f : J.Edge, Joins f z q ∧ ∃ R : Placement J z q, (outgoing J R.rank u).card = 1 := by
  obtain ⟨f,hf,g,hg,hfg⟩ := one_lt_card.mp
    (show 1 < (star J z).card by rw [show (star J z).card = 3 from h.cubic _ hz];decide)
  obtain ⟨p,hp⟩ := other_vertex (mem_star.mp hf)
  obtain ⟨q,hq⟩ := other_vertex (mem_star.mp hg)
  have hpq : p ≠ q := by
    intro he;subst q
    exact hfg (hs _ _ (vertices h.wf hp).2.2 _ _ (mem_star.mp hf)
      ((incident_ends hp p).mpr (.inr rfl)) (mem_star.mp hg) ((incident_ends hq p).mpr (.inr rfl)))
  have remote (v) (e : J.Edge) (he : Joins e z v) : v ∈ reduced J z :=
    mem_erase.mpr ⟨(vertices h.wf he).2.2.symm,List.mem_toFinset.mpr (vertices h.wf he).2.1⟩
  have hp' := remote _ _ hp
  have hq' := remote _ _ hq
  obtain ⟨r,R⟩ := num_id (fun i _ => delete_two h z i) hp' hq' hpq
  have hrev := invert R hp' hq'
  have hdr := adjoin h hs hp hq' R
  have hdt := adjoin h hs hq hp' hrev
  have hnu : u ≠ q := by intro he;subst u; exact hn g (Or.symm hq)
  rcases (make h hdr).interior _ hu hun hnu with he|he
  · exact ⟨q,g,hq,make h hdr,he⟩
  have hflip := flip_count h hu R (mem_erase.mpr ⟨hun,List.mem_toFinset.mpr hu⟩)
    (fun v e he => mem_erase.mpr ⟨fun hv => hn e (hv ▸ he),
      List.mem_toFinset.mpr (vertices h.wf he).2.1⟩)
  refine ⟨p,f,hp,make h hdt,?_⟩
  change (outgoing J (extend J z r) u).card = 2 at he
  change (outgoing J (extend J z (opposite (reduced J z) r)) u).card = 1
  rw [extend_at hun hn] at he ⊢
  rw [he] at hflip
  exact Nat.add_left_cancel (n:=2) (k:=1) hflip

end Gap.Adaptive.Cut
