import Gap.AdaptivePair

/-! # Completion of a shore of a two-edge cut by a virtual link -/
noncomputable section
namespace Gap.Adaptive.Policy.Side
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} (L : Side J) {b g : J.Edge} {i : ℕ} {S : Finset ℕ}

abbrev internal := internalLabels J L.U

def ends : Option ↥L.internal → ℕ × ℕ
  | none => (L.a,L.d)
  | some f => J.ends f.val

def graph : MGraph where
  verts := L.U.toList
  edges := List.ofFn fun i : Fin (Fintype.card (Option ↥L.internal)) =>
    L.ends ((Fintype.equivFin _).symm i)

def ids : Option ↥L.internal ≃ L.graph.Edge :=
  (Fintype.equivFin _).trans (finCongr (by simp [graph]))

def link := L.ids none

def keep (f : ↥L.internal) := L.ids (some f)

def ship (g : J.Edge) := if hg : g ∈ L.internal then L.keep ⟨g,hg⟩ else L.link

@[simp] lemma verts : L.graph.verts.toFinset = L.U := by simp [graph]

@[simp] lemma mem (i : ℕ) : i ∈ L.graph.verts ↔ i ∈ L.U := by simp [graph]

lemma ends_id (f : Option ↥L.internal) : L.graph.ends (L.ids f) = L.ends f := by
  simp only [MGraph.ends,graph,List.get_ofFn]
  change L.ends ((Fintype.equivFin (Option ↥L.internal)).symm (Fintype.equivFin _ f)) = _
  rw [Equiv.symm_apply_apply]

@[simp] lemma ends_link : L.graph.ends L.link = (L.a,L.d) := L.ends_id none

@[simp] lemma ends_keep (f : ↥L.internal) : L.graph.ends (L.keep f) = J.ends f.val := L.ends_id (some f)

@[simp] lemma keep_ne (f : ↥L.internal) : L.keep f ≠ L.link :=
  L.ids.injective.ne (Option.some_ne_none f)

lemma keep_inj : Function.Injective L.keep := fun _ _ he => Option.some.inj (L.ids.injective he)

lemma cases_label (f : L.graph.Edge) : f = L.link ∨ ∃ e, f = L.keep e := by
  obtain ⟨(_|e),rfl⟩ := L.ids.surjective f
  · exact Or.inl rfl
  exact Or.inr ⟨e,rfl⟩

lemma ship_keep (f : ↥L.internal) : L.ship f.val = L.keep f := dite_eq_left f.property

@[simp] lemma ship_e : L.ship L.e = L.link := dite_eq_right L.e_out
@[simp] lemma ship_f : L.ship L.f = L.link := dite_eq_right L.f_out

lemma ship_ends (hg : g ∈ L.internal) : L.graph.ends (L.ship g) = J.ends g :=
  by rw [ship,dite_eq_left hg,ends_keep]

lemma ship_inj (hg : g ∈ L.internal) {f : J.Edge} : L.ship f = L.ship g ↔ f = g := by
  refine ⟨?_,by rintro rfl; rfl⟩
  intro he
  unfold ship at he
  rw [dite_eq_left hg] at he
  split at he
  · exact congrArg Subtype.val (L.keep_inj he)
  exact (L.keep_ne _ he.symm).elim

lemma wf (h : Valid b) : L.graph.WF := by
  refine ⟨nodup_toList _,?_⟩
  intro p hp
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hp
  let f : L.graph.Edge := ⟨j,hj⟩
  have hh : L.graph.ends f = p := he
  rw [← hh]
  rcases L.cases_label f with he|⟨e,he⟩
  · rw [he,L.ends_link,L.mem,L.mem]
    exact ⟨L.left,L.right,L.distinct h⟩
  rw [he,L.ends_keep,L.mem,L.mem]
  obtain ⟨ha,hb⟩ := (mem_filter.mp e.property).2
  exact ⟨ha,hb,h.wf.fst_ne_snd _⟩

lemma x_out : L.x ∉ L.U := (mem_sdiff.mp (L.partition ▸ L.far)).2
lemma y_out : L.y ∉ L.U := (mem_sdiff.mp (L.partition ▸ L.endpt)).2

lemma local_cases (h : J.WF) (hi : i ∈ L.U) (he : J.Incident g i) :
    g ∈ L.internal ∨ (g = L.e ∧ i = L.a) ∨ (g = L.f ∧ i = L.d) := by
  rcases L.splits g h with hg|hg|rfl|rfl
  · exact Or.inl hg
  · have hx : i ∈ L.W := by
      obtain ⟨hm,hn⟩ := (mem_filter.mp hg).2
      rcases he with he|he <;> grind
    exact ((mem_sdiff.mp (L.partition ▸ hx)).2 hi).elim
  · exact Or.inr (Or.inl ⟨rfl,((incident_ends L.ax i).mp he).resolve_right
      (ne_of_mem_of_not_mem hi L.x_out)⟩)
  exact Or.inr (Or.inr ⟨rfl,((incident_ends L.dy i).mp he).resolve_right
    (ne_of_mem_of_not_mem hi L.y_out)⟩)

lemma incident (h : J.WF) (hi : i ∈ L.U) (he : J.Incident g i) :
    L.graph.Incident (L.ship g) i := by
  rcases L.local_cases h hi he with hg|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [MGraph.Incident,L.ship_ends hg];exact he
  · simp [MGraph.Incident]
  simp [MGraph.Incident]

lemma at_star (h : Valid b) (hi : i ∈ L.U)
    {P : J.Edge → Prop} {Q : L.graph.Edge → Prop}
    (he : ∀ f, J.Incident f i → (P f ↔ Q (L.ship f))) :
    degIn J P i = degIn L.graph Q i := by
  unfold degIn
  apply card_bij (fun g _ => L.ship g)
  · intro g hg
    obtain ⟨hp,hi'⟩ := (mem_filter.mp hg).2
    exact mem_filter.mpr ⟨mem_univ _,(he _ hi').mp hp,L.incident h.wf hi hi'⟩
  · intro f hf g hg hfg
    rcases L.local_cases h.wf hi (mem_filter.mp hf).2.2 with hf'|⟨rfl,hf'⟩|⟨rfl,hf'⟩
    · exact ((L.ship_inj hf').mp hfg.symm).symm
    · rcases L.local_cases h.wf hi (mem_filter.mp hg).2.2 with hg'|⟨rfl,_⟩|⟨rfl,hg'⟩
      · exact (L.ship_inj hg').mp hfg
      · rfl
      exact (L.distinct h (hf'.symm.trans hg')).elim
    · rcases L.local_cases h.wf hi (mem_filter.mp hg).2.2 with hg'|⟨rfl,hg'⟩|⟨rfl,_⟩
      · exact (L.ship_inj hg').mp hfg
      · exact (L.distinct h (hg'.symm.trans hf')).elim
      rfl
  intro f hf
  obtain ⟨hp,hi'⟩ := (mem_filter.mp hf).2
  have key (g) (hg : J.Incident g i) (heq : L.ship g = f) :
      g ∈ univ.filter (fun j => P j ∧ J.Incident j i) :=
    mem_filter.mpr ⟨mem_univ _,(he _ hg).mpr (heq.symm ▸ hp),hg⟩
  rcases L.cases_label f with rfl|⟨e,rfl⟩
  · rw [MGraph.Incident,L.ends_link] at hi'
    rcases hi' with ha|hd
    · exact ⟨L.e,key _ ((incident_ends L.ax _).mpr (.inl ha.symm)) L.ship_e,L.ship_e⟩
    exact ⟨L.f,key _ ((incident_ends L.dy _).mpr (.inl hd.symm)) L.ship_f,L.ship_f⟩
  rw [MGraph.Incident,L.ends_keep] at hi'
  exact ⟨e.val,key _ hi' (L.ship_keep e),L.ship_keep e⟩

lemma regular (h : Valid b) : Regular L.graph := by
  refine ⟨L.wf h,?_⟩
  intro i hi
  have hm := (L.mem _).mp hi
  rw [← degIn_true,← L.at_star h hm (P:=fun _ => True) (fun _ _ => Iff.rfl),degIn_true]
  exact h.cubic i (List.mem_toFinset.mp (L.sub hm))

end Gap.Adaptive.Policy.Side
