import Gap.Ring
import Gap.LineCover

/-!
# From ring covers to paths and cycles

Choose a representative in each connected component. On each odd ring
the positive entries of its alternating perturbation match exactly the
vertices other than this representative. The matching and the retained
unit edges fit together with degree at most two.
-/
noncomputable section
namespace Gap.RingLines
open Finset Slots
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V} {i j : V}
    {S P : Finset V}

def root (F : SimpleGraph V) (i : V) : V := Quot.out (F.connectedComponentMk i)

omit [Fintype V] [DecidableEq V] in
theorem reaches (F : SimpleGraph V) (i : V) : F.Reachable (root F i) i :=
  SimpleGraph.ConnectedComponent.exact (Quot.out_eq (F.connectedComponentMk i))

omit [Fintype V] [DecidableEq V] in
theorem root_eq (h : F.Reachable i j) : root F i = root F j :=
  congrArg Quot.out (SimpleGraph.ConnectedComponent.sound h)

def component (F : SimpleGraph V) (i : V) : Finset V :=
  univ.filter fun j => F.Reachable i j

omit [DecidableEq V] in
@[simp] theorem mem_component : j ∈ component F i ↔ F.Reachable i j := by
  simp [component]

omit [DecidableEq V] in
theorem component_sub (h : ClosedUnits F S) (hi : i ∈ S) : component F i ⊆ S := by
  intro j hj
  have hr := mem_component.mp hj
  clear hj
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hi
  | tail _ hxy ih => exact (h _ ih).2 (mem_neigh.mpr hxy)

omit [DecidableEq V] in
private theorem component_closed
    (h : ∀ j, F.Reachable i j → (neigh F j).card = 2) :
    ClosedUnits F (component F i) := by
  intro j hj
  have hr := mem_component.mp hj
  exact ⟨h j hr, fun k hk => mem_component.mpr (hr.trans (mem_neigh.mp hk).reachable)⟩

/-- Exactly one representative from each cycle component avoiding P. -/
def cycles (F : SimpleGraph V) (P : Finset V) : Finset V :=
  univ.filter fun i => root F i = i ∧ ClosedUnits F (component F i) ∧
    Disjoint (component F i) P

@[simp] theorem mem_cycles : i ∈ cycles F P ↔ root F i = i ∧
    ClosedUnits F (component F i) ∧ Disjoint (component F i) P := by
  simp [cycles]

/-- Equivalently, a collection of vertices meeting every such cycle. -/
def Hits (F : SimpleGraph V) (P B : Finset V) : Prop :=
  ∀ S, S.Nonempty → ClosedUnits F S → Disjoint S P → ∃ i ∈ S, i ∈ B

theorem cycles_hit (F : SimpleGraph V) (P : Finset V) : Hits F P (cycles F P) := by
  rintro S ⟨i,hi⟩ hc hp
  have hr := reaches F i
  have ht := component_sub hc hi (mem_component.mpr hr.symm)
  refine ⟨_,ht,mem_cycles.mpr ⟨root_eq hr,component_closed ?_,hp.mono_left (component_sub hc ht)⟩⟩
  exact fun j hj => (hc _ (component_sub hc ht (mem_component.mpr hj))).1

theorem cycles_le {B : Finset V} (h : Hits F P B) : (cycles F P).card ≤ B.card := by
  apply card_le_card_of_surjOn (root F)
  intro i hi
  obtain ⟨hr,hc,hp⟩ := mem_cycles.mp hi
  obtain ⟨j,hj,hb⟩ := h _ ⟨i,mem_component.mpr .rfl⟩ hc hp
  exact ⟨j,hb,(root_eq (mem_component.mp hj)).symm.trans hr⟩

omit [DecidableEq V] in
private theorem active (hi : (neigh F i).Nonempty) (hr : F.Reachable i j) :
    (neigh F j).Nonempty := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  cases hr with
  | refl => exact hi
  | tail _ hij => exact ⟨_,mem_neigh.mpr hij.symm⟩

theorem mem_rings (hc : Ring.Cycles F) : i ∈ cycles F ∅ ↔
    root F i = i ∧ (neigh F i).Nonempty := by
  rw [mem_cycles]
  constructor
  · rintro ⟨h,hs,_⟩
    exact ⟨h,card_pos.mp (by rw [(hs i (mem_component.mpr .rfl)).1]; decide)⟩
  · rintro ⟨h,hi⟩
    refine ⟨h,component_closed ?_,by simp⟩
    exact fun j hj => (hc j).resolve_left (card_pos.mpr (active hi hj)).ne'

/-- Use the same perturbation throughout a connected component. -/
private def matched (F : SimpleGraph V) (d : V → V → V → ℝ) : SimpleGraph V where
  Adj i j := F.Adj i j ∧ d (root F i) i j = 1/2 ∧ d (root F j) j i = 1/2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The matching leaves exactly one unfilled slot per ring. -/
theorem matching (hc : Ring.Cycles F) (hr : Rigid F) :
    ∃ M : SimpleGraph V, M ≤ F ∧ ∀ i, capacity F i + (neigh M i).card +
      (if i ∈ cycles F ∅ then 1 else 0) = 2 := by
  have ex (w : V) : ∃ d, (neigh F w).Nonempty → Ring.Elimination F w d := by
    by_cases hw : (neigh F w).Nonempty
    · obtain ⟨d,hd⟩ := Ring.exists_elimination hc hr hw
      exact ⟨d,fun _ => hd⟩
    · exact ⟨0,fun h => (hw h).elim⟩
  choose d hd using ex
  refine ⟨matched F d,fun _ _ h => h.1,?_⟩
  intro i
  by_cases ha : (neigh F i).Nonempty
  · have h := hd (root F i) (active ha (reaches F i).symm)
    have eq : neigh (matched F d) i =
        (neigh F i).filter (fun j => d (root F i) i j = 1/2) := by
      ext j
      simp only [mem_neigh,mem_filter]
      exact ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,by
        rw [← root_eq t.1.reachable,h.symm]; exact t.2⟩⟩
    rw [eq]
    by_cases hi : root F i = i
    · rw [hi] at h ⊢
      have he : (neigh F i).filter (fun j => d i i j = 1/2) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        obtain ⟨hj,hj'⟩ := mem_filter.mp hj
        linarith [h.drop j (mem_neigh.mp hj)]
      rw [he]
      simp [capacity,ha,mem_rings hc,hi]
    obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp ((hc i).resolve_left (card_pos.mpr ha).ne')
    have ha' : F.Adj i a := mem_neigh.mp (by rw [heq]; simp)
    have hb' : F.Adj i b := mem_neigh.mp (by rw [heq]; simp)
    have ht := h.alternate hc (Ne.symm hi) ha' hb' hab
    have hn := (h.support_iff hr i a).mpr ⟨ha',reaches F i⟩
    rw [capacity, ite_eq_left ha, ite_eq_right (show i ∉ cycles F ∅ from fun hm => hi ((mem_rings hc).mp hm).1), heq]
    rcases h.entries i a with hp|hp|hp
    · contradiction
    · have hq : d (root F i) i b = -(1/2) := by linarith
      norm_num [filter_insert,filter_singleton,hp,hq]
    · have hq : d (root F i) i b = 1/2 := by linarith
      norm_num [filter_insert,filter_singleton,hp,hq]
  · have he : neigh (matched F d) i = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun j hj => ha ⟨j,mem_neigh.mpr (mem_neigh.mp hj).1⟩
    simp [he,capacity,ha,mem_rings hc]

theorem retained_le (C : Cover G) : C.units ≤ C.U :=
  fun i _ h => mem_neigh.mp (C.full.subset i (mem_kept.mp h).1)

theorem union_degree (C : Cover G) {M : SimpleGraph V} (hm : M ≤ C.F) (i : V) :
    (neigh (C.units ⊔ M) i).card = (kept C.m i).card + (neigh M i).card := by
  have h : neigh (C.units ⊔ M) i = kept C.m i ∪ neigh M i := by
    ext j
    rw [mem_neigh,mem_union,mem_neigh]
    rfl
  rw [h]
  exact card_union_of_disjoint (disjoint_left.mpr fun j hj ht =>
    C.separate i j (retained_le C hj) (hm (mem_neigh.mp ht)))

/-- The number of vacant unit slots at an individual vertex. -/
def vacancy (C : Cover G) (i : V) := capacity C.F i - (kept C.m i).card

/-- The output retains all mutually marked edges, uses only ring edges
in addition, and incurs just the stated vacancies. -/
structure Completion (C : Cover G) (F : SimpleGraph V) : Prop where
  kept_le : C.units ≤ F
  le_union : F ≤ C.units ⊔ C.F
  degree : DegreeTwo F
  missing : ∀ i, 2 - (neigh F i).card = vacancy C i + if i ∈ cycles C.F ∅ then 1 else 0

theorem Completion.host {C : Cover G} (h : Completion C F) : F ≤ G :=
  h.le_union.trans (sup_le ((retained_le C).trans C.host) C.rings.host)

theorem complete (C : Cover G) : ∃ F, Completion C F := by
  obtain ⟨M,hm,hd⟩ := matching C.rings.degrees C.rings.rigid
  refine ⟨C.units ⊔ M,le_sup_left,sup_le_sup_left hm _,?_,?_⟩
  · intro i
    rw [union_degree C hm]
    have := hd i
    have := C.full.kept_le i
    omega
  · intro i
    rw [union_degree C hm,vacancy]
    have := hd i
    have := C.full.kept_le i
    omega

/-- A vertex of a path pays for each unused slot. Cycle components are
charged once via an existing payment or a new cycle representative. -/
def weight (F : SimpleGraph V) (P : Finset V) (i : V) : ℕ :=
  (2 - (neigh F i).card) + (if i ∈ P then 1 else 0) + (if i ∈ cycles F P then 1 else 0)

theorem charge (F : SimpleGraph V) (P : Finset V) : Lines.Charge F (weight F P) := by
  refine ⟨fun i => by unfold weight; omega,?_⟩
  intro A ha hc hd
  have hu : ClosedUnits F A := fun i hi =>
    ⟨hd i hi, fun j hj => hc i hi j (mem_neigh.mp hj)⟩
  have ex : ∃ i ∈ A, i ∈ P ∨ i ∈ cycles F P := by
    by_cases h : Disjoint A P
    · obtain ⟨i,hi,hp⟩ := cycles_hit F P A ha hu h
      exact ⟨i,hi,Or.inr hp⟩
    · obtain ⟨i,hi,hp⟩ := not_disjoint_iff.mp h
      exact ⟨i,hi,Or.inl hp⟩
  obtain ⟨i,hi,hp⟩ := ex
  apply le_trans _ (single_le_sum (f:=weight F P) (fun j _ => Nat.zero_le _) hi)
  rcases hp with h|h <;> unfold weight <;> rw [ite_eq_left h] <;> omega

theorem Completion.cost {C : Cover G} (h : Completion C F) :
    ∑ i, weight F C.P i = ∑ i, vacancy C i + (cycles C.F ∅).card + C.P.card +
      (cycles F C.P).card := by
  simp only [weight,h.missing,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,mul_one]

end Gap.RingLines
