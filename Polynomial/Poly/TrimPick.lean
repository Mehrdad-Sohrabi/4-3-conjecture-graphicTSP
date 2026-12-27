import Poly.Trim

namespace Poly.Trim
open Gap Gap.Slots Finset
variable {n : ℕ} {U F : SimpleGraph (Fin n)} {A B : Rows} {s : List ℕ}

def Clean (n : ℕ) (B : Rows) := ∀ i : Fin n, ∀ j ∈ row B i.val, j < n

def LocalFree (F : SimpleGraph (Fin n)) (M : Finset (Fin n)) :=
  ∀ a ∈ M, ∀ b ∈ M, ¬ F.Adj a b

structure Chosen (U F : SimpleGraph (Fin n)) (i : Fin n) (p : List ℕ) : Prop where
  valid : Valid n p
  subset : elems n p ⊆ neigh U i
  card : (elems n p).card = min (capacity F i) (neigh U i).card
  safe : Exception U F i ∨ LocalFree F (elems n p)

theorem free_one {M : Finset (Fin n)} (h : M.card ≤ 1) : LocalFree F M :=
  fun a ha b hb h => h.ne (card_le_one.mp ‹M.card ≤ 1› a ha b hb)

theorem two_cap (F : SimpleGraph (Fin n)) (i : Fin n) : capacity F i ≤ 2 := by
  unfold capacity; split <;> decide

theorem empty_iff (hf : Codes B F) (hb : Clean n B) (i : Fin n) :
    (row B i.val).isEmpty = true ↔ ¬(neigh F i).Nonempty := by
  rw [List.isEmpty_iff]
  constructor
  · rintro he ⟨j,hj⟩
    have := (hf.2 i j).mpr (mem_neigh.mp hj)
    simp [he] at this
  intro h
  exact List.eq_nil_iff_forall_not_mem.mpr fun j hj =>
    h ⟨⟨j,hb _ _ hj⟩,mem_neigh.mpr ((hf.2 i _).mp hj)⟩

theorem pair_mem (hf : Codes B F) (i j : Fin n)
    (hi : i ∈ elems n s) (hj : j ∈ elems n s) (hne : i ≠ j) (h : ¬F.Adj i j) :
    [i.val,j.val] ∈ pairs s B := by
  refine List.mem_flatMap.mpr ⟨i.val,mem_elems.mp hi,List.mem_map.mpr ⟨j.val,?_,rfl⟩⟩
  simp [mem_elems.mp hj,hf.2 i j,h,hne,← Fin.ext_iff]

theorem pair_spec (hf : Codes B F) (hs : Valid n s) {p : List ℕ} (hp : p ∈ pairs s B) :
    Valid n p ∧ elems n p ⊆ elems n s ∧ (elems n p).card = 2 ∧ LocalFree F (elems n p) := by
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  simp only [List.mem_filter,Bool.and_eq_true,bne_iff_ne] at hb
  let i : Fin n := ⟨a,hs.2 _ ha⟩
  let j : Fin n := ⟨b,hs.2 _ hb.1⟩
  have he : elems n [a,b] = {i,j} := by
    ext k
    simp [Fin.ext_iff,i,j]
  have hne : i ≠ j := fun h => hb.2.1 (congrArg Fin.val h)
  have hno : ¬F.Adj i j := by
    intro h
    have h' : b ∈ row B a := (hf.2 i j).mpr h
    simpa [h'] using hb.2.2
  rw [he]
  refine ⟨⟨by simp [hb.2.1],?_⟩,
    insert_subset (mem_elems.mpr ha) (singleton_subset_iff.mpr (mem_elems.mpr hb.1)),
    card_pair hne,?_⟩
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · exact hs.2 _ ha
    · exact hs.2 _ hb.1
  intro u hu w hw
  simp only [mem_insert,mem_singleton] at hu hw
  rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;> simp_all [F.adj_comm]

theorem take_spec (hs : Valid n s) {i : Fin n} (he : elems n s = neigh U i)
    {k : ℕ} (hk : capacity F i = k)
    (hg : Exception U F i ∨ LocalFree F (elems n (s.take k))) :
    Chosen U F i (s.take k) := by
  have hv := hs.sub (List.take_sublist k s)
  refine ⟨hv,?_,?_,hg⟩
  · rw [← he]
    exact fun _ h => mem_elems.mpr ((List.take_sublist k s).subset (mem_elems.mp h))
  rw [hv.card,List.length_take,hk,← he,hs.card]

theorem pick_spec (hf : Codes B F) (hb : Clean n B)
    (hd : DegreeTwo F) (h2 : SafeTwo U F (capacity F))
    (i : Fin n) (hs : Valid n s) (he : elems n s = neigh U i) :
    Chosen U F i (pick s B i.val) := by
  unfold pick
  split
  next hi =>
    rw [empty_iff hf hb i] at hi
    have hc : capacity F i = 2 := by simp [capacity,hi]
    cases hp : pairs s B with
    | nil =>
      apply take_spec hs he hc
      by_cases hh : 3 ≤ (neigh U i).card
      · left
        by_contra h
        obtain ⟨a,ha,b,hb,hab,hf'⟩ := good_pair hd hh h
        have := pair_mem hf a b (he.symm ▸ ha) (he.symm ▸ hb) hab hf'
        simp [hp] at this
      right
      have ht := hs.sub (List.take_sublist 2 s)
      by_cases h : (neigh U i).card = 2
      · have hl : s.length = 2 := by rw [← hs.card,he,h]
        rw [← hl,List.take_length,he]
        exact h2 i hc h
      apply free_one
      rw [ht.card,List.length_take,← hs.card,he]
      omega
    | cons p ps =>
      obtain ⟨hv,hh,hc',hg⟩ := pair_spec hf hs (show p ∈ pairs s B by simp [hp])
      rw [he] at hh
      exact ⟨hv,hh,by rw [hc,← hc',min_eq_left (card_le_card hh)]; rfl,Or.inr hg⟩
  next hi =>
    rw [empty_iff hf hb i] at hi
    have hc : capacity F i = 1 := by simp [capacity,not_not.mp hi]
    apply take_spec hs he hc
    right
    apply free_one
    rw [(hs.sub (List.take_sublist 1 s)).card,List.length_take]
    exact min_le_left _ _

end Poly.Trim
