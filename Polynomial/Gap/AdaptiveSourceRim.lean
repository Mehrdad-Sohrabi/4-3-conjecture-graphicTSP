import Gap.AdaptiveAlternative

/-! # An induced source rim exists

At the other endpoint c of the distinguished label, omit the other
two labels p and q. Any label a not incident to c lies on a cycle in
the remaining graph. Otherwise a, p and q form a non-star three-cut.
-/
noncomputable section
namespace Gap.Adaptive.Shortcut
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
variable {J : MGraph} {b a p q : J.Edge} {c z : ℕ}

lemma remaining (h : Primitive J) (hv : c ∈ J.verts) (hb : J.Incident b c) :
    ∃ p q, p ≠ q ∧ p ≠ b ∧ q ≠ b ∧ ∀ f, J.Incident f c ↔ f = b ∨ f = p ∨ f = q := by
  let A := univ.filter fun f => J.Incident f c
  have hmem : b ∈ A := mem_filter.mpr ⟨mem_univ _,hb⟩
  have hh : (A.erase b).card = 2 := by
    rw [card_erase_of_mem hmem,show A.card = 3 from h.cubic c hv]
  obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hh
  have hn : b ∉ ({p,q} : Finset J.Edge) := he ▸ notMem_erase b A
  rw [mem_insert,mem_singleton] at hn
  have eq : A = insert b {p,q} := by rw [← he,insert_erase hmem]
  refine ⟨p,q,hpq,by grind,by grind,fun f => ?_⟩
  have mem : f ∈ A ↔ J.Incident f c := by simp [A]
  rw [← mem,eq,mem_insert,mem_insert,mem_singleton]

lemma detour (h : Primitive J) (hs : SimpleStars J)
    (ha : ¬ J.Incident a c) (hp : J.Incident p c) (hq : J.Incident q c) (hne : p ≠ q) :
    Reach (univ \ {a,p,q}) (J.ends a).1 (J.ends a).2 := by
  let P : Finset J.Edge := univ \ {a,p,q}
  let R := Reach P (J.ends a).1
  let S := J.verts.toFinset.filter R
  have mem (v) (hv : v ∈ J.verts) : v ∈ S.toList ↔ R v := by simp [S,hv]
  by_contra hn
  have ha' : Crosses J S.toList a := by
    rw [Crosses,mem _ (h.wf.fst_mem a),mem _ (h.wf.snd_mem a)]
    exact iff_of_true (self _ _) hn
  have sub (f) (hf : Crosses J S.toList f) : f = a ∨ f = p ∨ f = q := by
    by_contra hnot
    have hi : f ∈ P := by simpa [P] using hnot
    have hh : R (J.ends f).1 ↔ R (J.ends f).2 := along h.wf hi _
    rw [Crosses,mem _ (h.wf.fst_mem f),mem _ (h.wf.snd_mem f)] at hf
    tauto
  have another (f) : ∃ i, i ≠ a ∧ i ≠ f ∧ Crosses J S.toList i := by
    by_contra! hh
    have hi (i) (hi : i ≠ a ∧ i ≠ f) :
        (J.ends i).1 ∈ S.toList ↔ (J.ends i).2 ∈ S.toList := by
      have := hh i hi.1 hi.2
      unfold Crosses at this
      tauto
    have ht := MGraph.Linked.iff_of_forall hi (h.pair_link hs a f a)
    unfold Crosses at ha'
    tauto
  obtain ⟨i,h₁,h₂,hi⟩ := another p
  obtain ⟨j,h₃,h₄,hj⟩ := another q
  have ie : i = q := by have := sub i hi; tauto
  have je : j = p := by have := sub j hj; tauto
  subst i j
  have hc : (univ.filter (Crosses J S.toList)).card = 3 := by
    have he : univ.filter (Crosses J S.toList) = {a,p,q} := by
      ext f
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      exact ⟨sub f,fun h' => by rcases h' with rfl|rfl|rfl <;> assumption⟩
    rw [he,card_insert_of_notMem (by simp; grind),card_pair hne]
  have odd : IsOddSet J S.toList := by
    have hv (v) (hv : v ∈ S.toList) : v ∈ J.verts :=
      List.mem_toFinset.mp (mem_filter.mp (mem_toList.mp hv)).1
    refine ⟨nodup_toList _,hv,?_⟩
    have ht := sum_degIn_list h.wf.fst_ne_snd (fun _ => True) S.toList
    rw [sum_congr rfl (fun v hv' => (degIn_true v).trans
      (h.cubic v (hv _ (List.mem_toFinset.mp hv')))),sum_const,smul_eq_mul,
      List.toFinset_card_of_nodup (nodup_toList _)] at ht
    simp only [true_and,hc] at ht
    rw [Nat.odd_iff]
    omega
  obtain ⟨v,hv,hv'⟩ := (h.oddCut _ odd).resolve_left (by omega)
  have hvne : v ≠ c := fun he => ha (he ▸ (hv' a).mp ha')
  exact hne (hs v c hvne p q ((hv' p).mp hj) hp ((hv' q).mp hi) hq)

theorem initial_rim (h : Primitive J) (hs : SimpleStars J) (hb : Joins b z c) :
    ∃ S, z ∈ S ∧ c ∉ S ∧ InducedRim J S := by
  obtain ⟨hz,hc,hne⟩ := Obstruction.vertices h.wf hb
  have hbz := (Obstruction.incident_ends hb z).mpr (.inl rfl)
  have hbc := (Obstruction.incident_ends hb c).mpr (.inr rfl)
  obtain ⟨a,_,_,hab,_,ha⟩ := remaining h hz hbz
  have haz := (ha a).mpr (.inr (.inl rfl))
  have hac : ¬J.Incident a c := fun hi => hab (hs z c hne a b haz hi hbz hbc)
  obtain ⟨p,q,hpq,_,_,hc'⟩ := remaining h hc hbc
  have hp := (hc' p).mpr (.inr (.inl rfl))
  have hq := (hc' q).mpr (.inr (.inr rfl))
  obtain ⟨R,hr,ho⟩ := detour h hs hac hp hq hpq
  have ha' : a ∉ R := fun h' => (mem_sdiff.mp (hr h')).2 (mem_insert_self _ _)
  let P := insert a R
  have ht : Through a P := by
    refine ⟨mem_insert_self _ _,fun v => ?_⟩
    have hh := ho v
    have hh' := h.wf.fst_ne_snd a
    rw [Nat.odd_iff] at hh
    unfold P
    rw [insert_deg ha',Nat.even_iff]
    simp only [MGraph.Incident]
    split <;> grind
  have zero : degree P c = 0 := by
    have sub : P.filter (fun f => J.Incident f c) ⊆ {b} := by
      intro i hi
      obtain ⟨hi,hic⟩ := mem_filter.mp hi
      rcases mem_insert.mp hi with rfl|hi
      · exact (hac hic).elim
      have hnot := (mem_sdiff.mp (hr hi)).2
      simp only [mem_insert,mem_singleton] at hnot
      rw [mem_singleton]
      have := (hc' i).mp hic
      tauto
    have le : degree P c ≤ 1 := (card_le_card sub).trans (by simp)
    have hh := ht.2 c
    rw [Nat.even_iff] at hh
    omega
  let U := J.verts.toFinset.erase c
  have sub : P ⊆ internalLabels J U := by
    intro i hi
    have hn : ¬J.Incident i c := fun hic =>
      (Nat.ne_of_gt (pos.mpr ⟨i,hi,hic⟩)) zero
    unfold MGraph.Incident at hn
    simp [internalLabels,U,h.wf.fst_mem i,h.wf.snd_mem i,not_or.mp hn]
  obtain ⟨S,hS,hz',H⟩ := induced_of_even h hs sub ht haz
  exact ⟨S,hz',fun hc' => notMem_erase _ _ (hS hc'),H⟩

end Gap.Adaptive.Shortcut
