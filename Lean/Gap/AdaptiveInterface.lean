import Gap.AdaptiveFavourable

/-! # The interface state of a matching law on a completed shore -/
noncomputable section
namespace Gap.Adaptive.Cut
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {U : Finset ℕ} {a : ℕ} {I : Type} [Fintype I] {p : I → ℝ}
    {B : I → (graph J U a).Edge → Bool}

def draw (B : (graph J U a).Edge → Bool) (f : J.Edge) : Bool :=
  decide (∃ e, old e = f ∧ B e = true)

lemma draw_old (B : (graph J U a).Edge → Bool) (e : (graph J U a).Edge) :
    draw B (old e) = B e := by
  have hh : (∃ i, old i = old e ∧ B i = true) ↔ B e = true := by
    constructor
    · rintro ⟨i,hi,he⟩
      obtain rfl := old_inj hi
      exact he
    exact fun h => ⟨e,rfl,h⟩
  simp [draw,hh]

lemma label (ha : a ∉ U) (h : Law (graph J U a) p B) :
    ∃ d : I → J.Edge, (∀ i, d i ∈ boundary J U) ∧
      (∀ i f, f ∈ boundary J U → (d i = f ↔ draw (B i) f = false)) ∧
      (∀ f, mass p d f = if f ∈ boundary J U then 1/3 else 0) := by
  have hh (i : I) : ∃ e : (graph J U a).Edge, ∀ f,
      (B i f = false ∧ (graph J U a).Incident f a) ↔ f = e := by
    have he := h.perfect i a ((mem_graph _).mpr (.inl rfl))
    unfold degIn at he
    obtain ⟨e,he⟩ := card_eq_one.mp he
    refine ⟨e,fun f => ?_⟩
    have hm := Finset.ext_iff.mp he f
    simpa only [mem_filter,mem_univ,true_and,mem_singleton] using hm
  choose e he using hh
  let d (i : I) := old (e i)
  have mem (i) : d i ∈ boundary J U :=
    (hub_incident ha _).mp (((he i _).mpr rfl).2)
  have on (i) (f) (hf : f ∈ boundary J U) : d i = f ↔ draw (B i) f = false := by
    obtain ⟨v,_,_,_,hj⟩ := Cubic3.witness hf
    have hm : f ∈ touched J U := by
      have := Cubic3.cross_mem.mp hf
      rw [mem_touch]; tauto
    obtain ⟨j,rfl⟩ := exists_old a hm
    rw [draw_old]
    have hi := (hub_incident ha _).mpr hf
    unfold d
    rw [old_inj.eq_iff,eq_comm,← he]
    tauto
  refine ⟨d,mem,on,fun f => ?_⟩
  split
  · rename_i hf
    have hm : f ∈ touched J U := by
      have := Cubic3.cross_mem.mp hf
      rw [mem_touch];tauto
    obtain ⟨j,rfl⟩ := exists_old a hm
    have ht : mass p d (old j) + (∑ i, if B i j then p i else 0) = ∑ i, p i := by
      rw [mass,sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [on i _ hf,draw_old]
      cases B i j <;> simp
    rw [h.total,h.marginals] at ht
    linarith
  · rename_i hf
    exact sum_eq_zero fun i hi => (hf ((mem_filter.mp hi).2 ▸ mem i)).elim

lemma projected {D : J.Edge → Prop} {F : (graph J U a).Edge → Prop}
    (ha : a ∉ U) (hf : IsPerfectMatching (graph J U a) F)
    (he : ∀ e : (graph J U a).Edge, D (old e) ↔ F e)
    {v} (hv : v ∈ U) : degIn J D v = 1 := by
  rw [← hf v ((mem_graph _).mpr (.inr hv)),degIn,degIn]
  symm
  apply card_bij (fun i _ => old i)
  · intro i hi
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,(he i).mpr h₁,(local_incident ha hv i).mp h₂⟩
  · exact fun _ _ _ _ hh => old_inj hh
  · intro f hfi
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hfi).2
    obtain ⟨e,rfl⟩ := exists_old a (local_touch hv h₂)
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,(he e).mp h₁,(local_incident ha hv e).mpr h₂⟩,rfl⟩

lemma law (H : Cubic3 J) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → J.Edge → Bool), Law J p B := by
  have hb : J.NoBridge := by
    intro e
    by_contra hn
    let R := J.Linked (fun f => f ≠ e) (J.ends e).1
    let U := J.verts.toFinset.filter R
    have mem (v) (hv : v ∈ J.verts) : v ∈ U ↔ R v := by simp [U,hv]
    have hu : U.Nonempty := ⟨_,(mem _ (H.wf.fst_mem e)).mpr (MGraph.Linked.refl _ _)⟩
    have lo := H.cut U (filter_subset _ _) hu ⟨_,H.wf.snd_mem e,
      mt (mem _ (H.wf.snd_mem e)).mp hn⟩
    have sub : boundary J U ⊆ {e} := by
      intro f hf
      rw [mem_singleton]
      by_contra hfe
      rw [Cubic3.cross_mem,mem _ (H.wf.fst_mem f),mem _ (H.wf.snd_mem f)] at hf
      have h : R (J.ends f).1 ↔ R (J.ends f).2 :=
        ⟨fun h => h.trans (MGraph.linked_ends hfe),fun h => h.trans (MGraph.linked_ends hfe).symm⟩
      tauto
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨I,inst,p,B,hp,hs,hb,hm⟩ := parity_BSS J H.wf hb
  refine ⟨I,inst,p,B,hp,hs,?_,hm⟩
  intro i v hv
  have ht := (hb i v hv).2 (H.cubic v hv)
  rw [TwoThirds.degOf_ind_eq] at ht
  have hh := TwoThirds.degIn_not_add (K := J) (fun e => B i e = true) v
  rw [ht,H.cubic _ hv] at hh
  simp only [Bool.not_eq_true] at hh
  omega

end Gap.Adaptive.Cut
