import Gap.QuotientLinks

/-!
# Members of a marked cover

Compute the partition before replacing exceptional four-vertex pieces.
The retained ring triangle and the two mutually marked spokes in each
such piece give the same bridge component as its paid cycle.
-/
noncomputable section
namespace Gap.Cover
open Finset Slots Contraction RingLines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (C : Cover G) {i j : V}

def packing := C.units ⊔ C.F

abbrev Piece := Member C.packing

def owner := part C.packing

def Corner (i : V) := (neigh C.F i).Nonempty

def RingMember (A : C.Piece) := ∃ i, C.owner i = A ∧ C.Corner i

lemma packing_host : C.packing ≤ G := sup_le C.units_host C.rings.host

lemma packing_degree (i : V) : (neigh C.packing i).card =
    (kept C.m i).card + (neigh C.F i).card := union_degree C le_rfl i

lemma cap_corner (h : C.Corner i) : capacity C.F i = 1 := by
  unfold Corner at h
  simp [capacity,h]

lemma two_corner (h : C.Corner i) : (neigh C.F i).card = 2 :=
  (C.rings.degrees i).resolve_left (card_pos.mpr h).ne'

lemma subcubic (i : V) : (neigh C.packing i).card ≤ 3 := by
  rw [C.packing_degree]
  by_cases h : C.Corner i
  · have hk := C.full.kept_le i
    rw [C.cap_corner h] at hk
    rw [C.two_corner h]
    omega
  · have hk := C.units_small i
    rw [C.neighbors] at hk
    have hc := not_nonempty_iff_eq_empty.mp h
    rw [hc,card_empty]
    omega

private lemma stays (h : C.F.Adj i j) (s : V → Prop) (hs : Thin C.packing s)
    (hi : s i) : s j := by
  by_contra hj
  let S := univ.filter fun k => s k ∧ C.Corner k
  have hi' : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi,j,mem_neigh.mpr h⟩
  have hc : Forest.Closed (Lines.breakAt C.F i j) S := by
    intro u hu v he
    have hex := (mem_filter.mp hu).2.1
    refine mem_filter.mpr ⟨mem_univ _,?_,u,mem_neigh.mpr he.1.symm⟩
    exact by_contra fun hv => he.2.1 (hs (Or.inr he.1) hex hv (Or.inr h) hi hj)
  have hs' := Lines.reconnect hi' (mem_neigh.mpr h) hc
    (fun _ hk => C.two_corner (mem_filter.mp hk).2.2)
  exact hj (mem_filter.mp (hs' i hi' j h)).2.1

lemma red : C.F ≤ core C.packing := by
  intro i j h
  exact ⟨.inr h,fun s hs => ⟨C.stays h s hs,C.stays h.symm s hs⟩⟩

lemma ring_together (h : C.F.Reachable i j) : C.owner i = C.owner j :=
  same.mpr (h.mono C.red)

lemma plain_off_ring (h : Contraction.Plain (C.owner i)) : ¬ C.Corner i := by
  rintro ⟨j,hj⟩
  exact (plain_iff _ _).mp h j (C.red (mem_neigh.mp hj))

lemma plain_slots (h : Contraction.Plain (C.owner i)) :
    (neigh (prescribed C.packing) (C.owner i)).card = (kept C.m i).card ∧
    capacity C.F i = 2 := by
  have hh := C.plain_off_ring h
  refine ⟨?_,by simp [capacity,show ¬(neigh C.F i).Nonempty from hh]⟩
  unfold owner
  rw [plain_degree h,C.packing_degree,not_nonempty_iff_eq_empty.mp hh,card_empty,add_zero]

lemma noncorner (h : ¬Contraction.Plain (C.owner i)) (hc : ¬ C.Corner i) :
    (kept C.m i).card = 2 ∧ neigh (core C.packing) i = kept C.m i := by
  have hs : neigh (core C.packing) i ⊆ kept C.m i := by
    intro j hj
    rcases (mem_neigh.mp hj).1 with he|he
    · exact he
    · exact (hc ⟨j,mem_neigh.mpr he⟩).elim
  have h1 := degree h
  have h2 := C.units_small i
  rw [C.neighbors] at h2
  exact ⟨le_antisymm h2 (h1.trans (card_le_card hs)),eq_of_subset_of_card_le hs (h2.trans h1)⟩

/-- In a nonsingleton member, any prescribed incidence is a unit
edge at a corner. Each such corner has exactly its two red neighbors
inside the member and no second unit incidence. -/
lemma bridge_corner (h : C.packing.Adj i j) (hne : C.owner i ≠ C.owner j)
    (hp : ¬Contraction.Plain (C.owner i)) :
    C.Corner i ∧ kept C.m i = {j} ∧ neigh (core C.packing) i = neigh C.F i := by
  have hu : j ∈ kept C.m i := by
    rcases h with he|he
    · exact he
    · exact (hne (C.ring_together he.reachable)).elim
  have hc : C.Corner i := by
    by_contra hn
    rw [← (C.noncorner hp hn).2] at hu
    exact hne (internal.mp (mem_neigh.mp hu)).2
  have hk : kept C.m i = {j} := by
    refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu) ?_).symm
    rw [card_singleton,← C.cap_corner hc]
    exact C.full.kept_le i
  refine ⟨hc,hk,?_⟩
  ext k
  rw [mem_neigh,mem_neigh]
  constructor
  · intro he
    rcases he.1 with hh|hh
    · change k ∈ kept C.m i at hh
      rw [hk,mem_singleton] at hh
      subst k
      exact (hne (internal.mp he).2).elim
    exact hh
  exact fun h => C.red h

lemma cycle_piece {A : C.Piece} (hn : ¬Contraction.Plain A) (h : ¬C.RingMember A) :
    Slots.Closed C.m (fiber A) := by
  intro i hi
  have he : C.owner i = A := mem_fiber.mp hi
  subst A
  obtain ⟨hd,hk⟩ := C.noncorner hn (fun hc => h ⟨i,rfl,hc⟩)
  refine ⟨hd,?_⟩
  rw [← hk]
  exact fun j hj => mem_fiber.mpr (internal.mp (mem_neigh.mp hj)).2.symm

lemma designated {i} (hc : C.Corner i) (hd : (neigh (core C.packing) i).card = 2) :
    (kept C.m i = ∅) ∨ ∃ j, kept C.m i = {j} ∧ C.owner i ≠ C.owner j := by
  by_cases hn : (kept C.m i).Nonempty
  · obtain ⟨j,hj⟩ := hn
    have he : C.packing.Adj i j := .inl hj
    have ho : C.owner i ≠ C.owner j := by
      intro h
      have hsub : neigh C.F i ⊂ neigh (core C.packing) i :=
        ⟨fun _ hm => mem_neigh.mpr (C.red (mem_neigh.mp hm)),fun hin =>
          C.separate i j (retained_le C hj) (mem_neigh.mp
            (hin (mem_neigh.mpr (internal.mpr ⟨he,h⟩))))⟩
      have := card_lt_card hsub
      rw [hd,C.two_corner hc] at this
      omega
    exact .inr ⟨j,(C.bridge_corner he ho (fun hp => C.plain_off_ring hp hc)).2.1,ho⟩
  exact .inl (not_nonempty_iff_eq_empty.mp hn)

end Gap.Cover
