import Gap.AdaptiveBoundary

/-! # A detour and an induced rim through a prescribed edge -/
noncomputable section
namespace Gap.Adaptive.Peripheral
open Finset GraphicTSP GraphicTSP.Matching Shortcut
open scoped Classical
variable {J : MGraph} {a : J.Edge} {D U : Finset ℕ} {x y : ℕ}
    {P : Finset J.Edge}

lemma linked_of_odd (h : J.WF) {F : J.Edge → Prop}
    (sub : ∀ e ∈ P, F e) (ho : ∀ v, Odd (degree P v) ↔ (v = x ↔ v ≠ y))
    (hx : x ∈ J.verts) : J.Linked F x y := by
  by_contra hn
  let T := J.verts.toFinset.filter (J.Linked F x)
  have mem (v) (hv : v ∈ J.verts) : v ∈ T ↔ J.Linked F x v := by simp [T,hv]
  have a : x ∈ T := (mem _ hx).mpr (MGraph.Linked.refl _ _)
  have b : y ∉ T := fun hy => hn (mem_filter.mp hy).2
  have odd : Odd (∑ v ∈ T, degree P v) := by
    rw [← add_sum_erase _ _ a]
    have he := even_sum (s := T.erase x) (degree P) (fun v hv => by
      obtain ⟨hv,ht⟩ := mem_erase.mp hv
      have hh := ho v
      rw [Nat.odd_iff] at hh
      rw [Nat.even_iff]
      have hv' : v ≠ y := fun he => b (he ▸ ht)
      grind)
    have hh := (ho x).mpr (iff_of_true rfl (fun he => b (he ▸ a)))
    exact hh.add_even he
  let R (i : J.Edge) := i ∈ P
  let decR : DecidablePred R := fun _ => Classical.propDecidable _
  have cut : (univ.filter fun e => R e ∧ ((J.ends e).1 ∈ T ↔ (J.ends e).2 ∉ T)) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro e _ ⟨he,ht⟩
    rw [mem _ (h.fst_mem e),mem _ (h.snd_mem e)] at ht
    have hl := MGraph.linked_ends (sub e he)
    have hh : J.Linked F x (J.ends e).1 ↔ J.Linked F x (J.ends e).2 :=
      ⟨fun h' => h'.trans hl,fun h' => h'.trans hl.symm⟩
    tauto
  have ht := sum_degIn h.fst_ne_snd R T
  rw [cut,card_empty,add_zero] at ht
  simp only [degree_eq] at odd
  change Odd (∑ v ∈ T, degIn J R v) at odd
  rw [ht,Nat.odd_iff] at odd
  omega

lemma route_of_rim (h : J.WF) (H : InducedRim J U) (hD : Disjoint U D)
    (ha : Joins a x y) (hi : a ∈ internalLabels J U) : Route a D x y := by
  have hin (v) (hv : J.Incident a v) := disjoint_left.mp hD (InducedRim.inside hi hv)
  let P := (internalLabels J U).erase a
  refine ⟨hin _ ((Obstruction.incident_ends ha _).mpr (.inl rfl)),
    hin _ ((Obstruction.incident_ends ha _).mpr (.inr rfl)),
    linked_of_odd (P := P) h ?_ ?_ (Obstruction.vertices h ha).1⟩
  · intro e he
    obtain ⟨hne,hm⟩ := mem_erase.mp he
    obtain ⟨hl,hr⟩ := (mem_filter.mp hm).2
    exact ⟨hne,disjoint_left.mp hD hl,disjoint_left.mp hD hr⟩
  · intro v
    have hd := insert_deg (notMem_erase a (internalLabels J U)) v
    rw [insert_erase hi,degree_eq] at hd
    have hh := H.even v
    have hn := (Obstruction.vertices h ha).2.2
    have ht := Obstruction.incident_ends ha v
    rw [Nat.even_iff] at hh
    rw [Nat.odd_iff]
    unfold P
    split at hd <;> grind

lemma rim_of_route (h : Primitive J) (hs : SimpleStars J) (ha : Joins a x y)
    (hr : Route a D x y) :
    ∃ U, Disjoint U D ∧ a ∈ internalLabels J U ∧ InducedRim J U ∧ Together J U := by
  let P := univ.filter (permit a D)
  obtain ⟨hx,hy,hl⟩ := hr
  have along' (f) (hf : permit a D f) :
      Reach P x (J.ends f).1 ↔ Reach P x (J.ends f).2 :=
    along h.wf (mem_filter.mpr ⟨mem_univ _,hf⟩) x
  obtain ⟨R,hr,ho⟩ := (MGraph.Linked.iff_of_forall along' hl).mp (self _ _)
  have ha' : a ∉ R := fun hh => (mem_filter.mp (hr hh)).2.1 rfl
  have ht : Through a (insert a R) := by
    refine ⟨mem_insert_self _ _,fun v => ?_⟩
    have hh := ho v
    have hh' := (Obstruction.vertices h.wf ha).2.2
    have he := Obstruction.incident_ends ha v
    rw [Nat.odd_iff] at hh
    rw [insert_deg ha',Nat.even_iff]
    split <;> grind
  let V := J.verts.toFinset \ D
  let A := internalLabels J V
  have sub : insert a R ⊆ A := by
    intro f hf
    have hv : (J.ends f).1 ∉ D ∧ (J.ends f).2 ∉ D := by
      rcases mem_insert.mp hf with rfl|hh
      · rcases ha with he|he <;> rw [he] <;> exact by grind
      exact (mem_filter.mp (hr hh)).2.2
    simp [A,V,internalLabels,h.wf.fst_mem f,h.wf.snd_mem f,hv]
  let F := A.powerset.filter (Through a)
  have hne : F.Nonempty := ⟨_,mem_filter.mpr ⟨mem_powerset.mpr sub,ht⟩⟩
  obtain ⟨Q,hQ,hmin⟩ := exists_min_image F card hne
  have m : Smallest A a Q := ⟨mem_powerset.mp (mem_filter.mp hQ).1,(mem_filter.mp hQ).2,
    fun R hr he => hmin _ (mem_filter.mpr ⟨mem_powerset.mpr hr,he⟩)⟩
  obtain ⟨ha',hb⟩ := m.induced h hs
  have subQ : Q ⊆ internalLabels J (support Q) := by
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _,
      (mem_support h.wf _).mpr (pos.mpr ⟨f,hf,Or.inl rfl⟩),
      (mem_support h.wf _).mpr (pos.mpr ⟨f,hf,Or.inr rfl⟩)⟩
  refine ⟨support Q,disjoint_left.mpr fun _ hu => (mem_sdiff.mp (ha' hu)).2,
    subQ m.2.1.1,hb,?_⟩
  intro u hu v hv
  obtain ⟨L,hL,ho⟩ := m.reach h.wf ((mem_support h.wf _).mp hu) ((mem_support h.wf _).mp hv)
  exact linked_of_odd h.wf (fun _ he => subQ (hL he)) ho (hb.verts h.wf u hu)

end Gap.Adaptive.Peripheral
