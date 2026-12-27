import Gap.Adaptive

/-! # Producing mixed spare statuses

Only the cut of an induced cycle is needed. Its labels are the special
edge zc and the spares at the other vertices. Odd-cut parity gives both
statuses on every odd such cycle once the matching avoids zc.
-/

namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
noncomputable section

variable {J : MGraph} {X Y : Type} {M : J.Edge → Prop}
variable {C : X → Turn J} {D : Y → Turn J} {port : J.Edge}

/-- The primitive cut hypothesis excludes every bridge, since a
single-edge shore in a cubic graph has odd cardinality. -/
theorem Primitive.noBridge (h : Primitive J) : J.NoBridge := by
  intro e
  by_contra hn
  let R := J.Linked (fun j => j ≠ e)
  let U := J.verts.toFinset.filter (R (J.ends e).1)
  let S := U.toList
  have mem (v) (hv : v ∈ J.verts) : v ∈ S ↔ R (J.ends e).1 v := by simp [S,U,hv]
  have hc : univ.filter (Crosses J S) = {e} := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton,Crosses,
      mem _ (h.wf.fst_mem j),mem _ (h.wf.snd_mem j)]
    by_cases hj : j = e
    · subst j
      exact iff_of_true (iff_of_true (MGraph.Linked.refl _ _) hn) rfl
    have he : R (J.ends j).1 (J.ends j).2 := MGraph.linked_ends hj
    have he' : R (J.ends e).1 (J.ends j).1 ↔ R (J.ends e).1 (J.ends j).2 :=
      ⟨fun h' => MGraph.Linked.trans h' he,
       fun h' => MGraph.Linked.trans h' (MGraph.Linked.symm he)⟩
    tauto
  have hm (v) (hv : v ∈ S) : v ∈ J.verts :=
    List.mem_toFinset.mp (mem_filter.mp (mem_toList.mp hv)).1
  have ho : IsOddSet J S := by
    refine ⟨nodup_toList _,hm,?_⟩
    have hn' := sum_degIn_list h.wf.fst_ne_snd (fun _ => True) S
    rw [sum_congr rfl (fun v hv => (degIn_true v).trans
      (h.cubic v (hm _ (List.mem_toFinset.mp hv)))),sum_const,smul_eq_mul,
      List.toFinset_card_of_nodup (nodup_toList _)] at hn'
    simp only [true_and,hc,card_singleton] at hn'
    rw [Nat.odd_iff]
    unfold S at hn' ⊢
    omega
  rcases h.oddCut S ho with hk|⟨v,hv,hc'⟩
  · rw [hc,card_singleton] at hk; omega
  have hd := h.cubic _ hv
  unfold MGraph.deg at hd
  rw [show univ.filter (fun e => J.Incident e v) = univ.filter (Crosses J S) from
    filter_congr (fun j _ => (hc' j).symm),hc,card_singleton] at hd
  omega

/-- The uniform distribution of complementary matching bits. -/
theorem Primitive.law (h : Primitive J) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → J.Edge → Bool), Law J p B := by
  obtain ⟨I,inst,p,B,hp,hs,hb,hm⟩ := parity_BSS J h.wf h.noBridge
  refine ⟨I,inst,p,B,hp,hs,?_,hm⟩
  intro i v hv
  have ht := (hb i v hv).2 (h.cubic v hv)
  rw [TwoThirds.degOf_ind_eq] at ht
  have hh := TwoThirds.degIn_not_add (K := J) (fun e => B i e = true) v
  rw [ht,h.cubic _ hv] at hh
  simp only [Bool.not_eq_true] at hh
  omega

theorem Primitive.avoiding (h : Primitive J) (e : J.Edge) :
    ∃ M, IsPerfectMatching J M ∧ ¬ M e := by
  obtain ⟨I,inst,p,B,hl⟩ := h.law
  obtain ⟨i,hi⟩ : ∃ i, B i e = true := by
    by_contra! hn
    have hm := hl.marginals e
    norm_num [hn] at hm
  exact ⟨_,hl.perfect i,by simp [hi]⟩

/-- Record just the odd shore and its complete list of boundary labels. -/
def OddRim (C : X → Turn J) (port : J.Edge) : Prop :=
  ∃ S, IsOddSet J S ∧ ∀ e, Crosses J S e ↔ e = port ∨ ∃ x, (C x).spare = e

theorem OddRim.mixed (hC : OddRim C port) (h : Primitive J)
    (hM : IsPerfectMatching J M) (hp : ¬ M port) : Mixed C M := by
  obtain ⟨S,hs,he⟩ := hC
  have ho := odd_card_crosses_of_isPerfectMatching h.wf hM hs
  let U := univ.filter fun e => M e ∧ Crosses J S e
  constructor
  · obtain ⟨e,hmem⟩ := card_pos.mp ho.pos
    obtain ⟨hm,hc⟩ := (mem_filter.mp hmem).2
    rcases (he e).mp hc with rfl|⟨x,rfl⟩
    · contradiction
    exact ⟨x,hm⟩
  · by_contra! hall
    have hu : univ.filter (Crosses J S) = insert port U := by
      ext e
      simp only [U,mem_filter,mem_univ,true_and,mem_insert,he]
      grind
    have hu' : port ∉ U := by simp [U,hp]
    have hodd := odd_card_crosses_of_isCubic h.wf h.cubic hs
    rw [hu,card_insert_of_notMem hu',Nat.odd_iff] at hodd
    change Odd U.card at ho
    rw [Nat.odd_iff] at ho
    omega

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
variable {s r t : V} {φ : E → J.Edge} {A : Variations G t J φ X Y}

/-- No matching witness is required when both cycles are odd. -/
theorem saving_odd (h : Primitive J) (hC : OddRim A.C port) (hD : OddRim A.D port) :
    Saving A := by
  obtain ⟨M,hM,hp⟩ := h.avoiding port
  exact saving_of_matching A h hM (hC.mixed h hM hp) (hD.mixed h hM hp)

/-- The case with no two-factor containing the whole source cycle. -/
theorem saving_source (h : Primitive J) (u : X) (v : Y)
    (hc : ∀ M, IsPerfectMatching J M → ∃ x, ¬ M (A.C x).spare) : Saving A := by
  obtain ⟨I,inst,p,B,hl⟩ := h.law
  apply move_source A hl u v
  intro i
  simpa using hc _ (hl.perfect i)

theorem two_terminal_odd (h : Primitive J) (ha : TwoCompletion A s port)
    (hC : OddRim A.C port) (hD : OddRim A.D port) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  (saving_odd h hC hD).two_terminal ha

theorem three_terminal_odd (h : Primitive J) {spoke : Fin 3 → J.Edge}
    (ha : ThreeCompletion A s r spoke) (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t)
    (hC : OddRim A.C (spoke 2)) (hD : OddRim A.D (spoke 2)) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  (saving_odd h hC hD).three_terminal ha hsr hst hrt

end
end Gap.Adaptive
