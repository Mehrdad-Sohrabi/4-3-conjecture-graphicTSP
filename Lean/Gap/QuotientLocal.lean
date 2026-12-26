import Gap.QuotientAssembly

/-!
# Local incidence checks in the contraction

No retained unit cycle lies in a ring member. The ordinary members have
at least four vertices. At a noncorner both incident unit edges have
the same bridge status. A triangle of a nonexceptional ring member
has only corner vertices.
-/
noncomputable section
namespace Gap.Cover
open Finset Slots Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (C : Cover G) {A : C.Piece} {i j k : V}

lemma chain_step (hc : ¬C.Corner i) (hj : j ∈ kept C.m i) (hk : k ∈ kept C.m i) :
    C.owner i = C.owner j ↔ C.owner i = C.owner k := by
  by_cases hp : Contraction.Plain (C.owner i)
  · have out {v} (hv : v ∈ kept C.m i) : C.owner i ≠ C.owner v :=
      fun h => (C.units_host (show C.units.Adj i v from hv)).ne (hp _ _ rfl h.symm)
    exact iff_of_false (out hj) (out hk)
  have inside {v} (hv : v ∈ kept C.m i) : C.owner i = C.owner v := by
    rw [← (C.noncorner hp hc).2] at hv
    exact (internal.mp (mem_neigh.mp hv)).2
  exact iff_of_true (inside hj) (inside hk)

lemma cycle_avoids_ring {S : Finset V} (hs : Slots.Closed C.m S)
    (hi : i ∈ S) : ¬C.RingMember (C.owner i) := by
  have off (x : V) (hx : x ∈ S) : ¬C.Corner x := by
    intro h
    have hh := C.full.kept_le x
    rw [C.cap_corner h,(hs x hx).1] at hh
    omega
  have step {x y} (hx : x ∈ S) (he : (core C.packing).Adj x y) : y ∈ S := by
    rcases he.1 with hu|hr
    · exact (hs _ hx).2 hu
    · exact (off _ hx ⟨y,mem_neigh.mpr hr⟩).elim
  rintro ⟨v,hv,hc⟩
  apply off v _ hc
  have hr := same.mp hv.symm
  clear hv hc
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hi
  | tail _ he ih => exact step ih he

lemma ordinary_size (h : C.Ordinary A) : 4 ≤ (fiber A).card := by
  obtain ⟨v,hv⟩ := onto C.packing A
  have hv' := mem_fiber.mpr hv
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (h.1 v hv').1
  have ha : a ∈ kept C.m v := by simp [he]
  have hb : b ∈ kept C.m v := by simp [he]
  have ha' := (h.1 v hv').2 ha
  have hb' := (h.1 v hv').2 hb
  have hva : v ≠ a := (show C.units.Adj v a from ha).ne
  have hvb : v ≠ b := (show C.units.Adj v b from hb).ne
  have hv'' := kept_symm.mp ha
  have hh := (h.1 a ha').1
  have he' : 0 < ((kept C.m a).erase v).card := by
    rw [card_erase_of_mem hv'',hh]; decide
  obtain ⟨c,hc⟩ := card_pos.mp he'
  obtain ⟨hcv,hc⟩ := mem_erase.mp hc
  have hc' := (h.1 a ha').2 hc
  have hac : a ≠ c := (show C.units.Adj a c from hc).ne
  have hbc : b ≠ c := by
    intro e
    subst c
    exact h.2.2.2 _ hv' _ ha' _ hb' ha hc (kept_symm.mp hb)
  have sub : ({v,a,b,c} : Finset V) ⊆ fiber A :=
    insert_subset hv' (insert_subset ha' (insert_subset hb' (singleton_subset_iff.mpr hc')))
  simpa [hva,hvb,hcv.symm,hab,hac,hbc] using card_le_card sub

lemma full_pair (hi : j ∈ kept C.m i) (hj : k ∈ kept C.m i) (hne : j ≠ k) :
    kept C.m i = {j,k} := by
  refine (eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj)) ?_).symm
  rw [card_pair hne,← C.neighbors]
  exact C.units_small _

lemma triangle_cycle (hi : j ∈ kept C.m i) (hj : k ∈ kept C.m j)
    (hk : i ∈ kept C.m k) : Slots.Closed C.m {i,j,k} := by
  have hij := (show C.units.Adj i j from hi).ne
  have hjk := (show C.units.Adj j k from hj).ne
  have hki := (show C.units.Adj k i from hk).ne
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · rw [C.full_pair hi (kept_symm.mp hk) hjk,card_pair hjk]
    simp
  · rw [C.full_pair hj (kept_symm.mp hi) hki,card_pair hki]
    exact ⟨rfl,insert_subset (by simp) (singleton_subset_iff.mpr (by simp))⟩
  · rw [C.full_pair hk (kept_symm.mp hj) hij,card_pair hij]
    simp

lemma triangle_corner (h : C.RingMember (C.owner i)) (hn : ¬ C.Exceptional (C.owner i))
    (hi : C.packing.Adj i j) (hj : C.packing.Adj j k) (hk : C.packing.Adj k i) :
    C.Corner i := by
  by_contra hc
  have hij : j ∈ kept C.m i := Or.resolve_right hi (fun he => hc ⟨_,mem_neigh.mpr he⟩)
  have hik : k ∈ kept C.m i := Or.resolve_right hk.symm (fun he => hc ⟨_,mem_neigh.mpr he⟩)
  rcases hj with hu|hr
  · exact C.cycle_avoids_ring (C.triangle_cycle hij hu (kept_symm.mp hik)) (by simp) h
  exact C.noReturn _ (C.unaffected hn (mem_fiber.mpr rfl)) _ hij _ hik hr

end Gap.Cover
