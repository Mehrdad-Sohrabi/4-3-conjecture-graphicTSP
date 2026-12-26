import Gap.Quotient

/-!
# Internal edges and member classification

A cut with a unique internal crossing could be changed by flipping
a bridge shore. This removes that bridge from the cut without changing
any internal separation. Minimizing the cut size proves bridgelessness
inside each member. At an internal vertex at least two edges survive.
-/
noncomputable section
namespace Gap.Contraction
open Finset Slots
open scoped Classical

variable {V : Type} {M G : SimpleGraph V} {i j : V}

def Plain (A : Member M) : Prop := ∀ i j, part M i = A → part M j = A → i = j

lemma plain_iff (M : SimpleGraph V) (i : V) :
    Plain (part M i) ↔ ∀ j, ¬ (core M).Adj i j := by
  constructor
  · intro h j he
    exact he.ne (h _ _ rfl (internal.mp he).2.symm)
  · intro h
    have eq {z} (hz : part M z = part M i) : z = i := by
      have hr := same.mp hz
      clear hz
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      cases hr with
      | refl => rfl
      | tail _ he => exact (h _ he.symm).elim
    exact fun _ _ hi hj => (eq hi).trans (eq hj).symm

variable [Fintype V] [DecidableEq V]

def fiber (A : Member M) := univ.filter (fun i => part M i = A)

omit [DecidableEq V] in
@[simp] lemma mem_fiber {A : Member M} : i ∈ fiber A ↔ part M i = A := by simp [fiber]

omit [DecidableEq V] in
lemma partition (M : SimpleGraph V) (i : V) : ∃! A : Member M, i ∈ fiber A :=
  ⟨part M i,mem_fiber.mpr rfl,fun _ h => (mem_fiber.mp h).symm⟩

omit [DecidableEq V] in
lemma total (M : SimpleGraph V) : ∑ A : Member M, (fiber A).card = Fintype.card V := by
  simp only [fiber,card_filter]
  rw [sum_comm]
  simp

private def across (M : SimpleGraph V) (S : Finset V) :=
  univ.filter fun p : V × V => M.Adj p.1 p.2 ∧ ¬(p.1 ∈ S ↔ p.2 ∈ S)

private lemma reduce_cut (S : Finset V) (h : M.Adj i j)
    (hi : i ∈ S) (hj : j ∉ S) (hn : part M i ≠ part M j)
    (r : V) : ∃ T : Finset V, (∀ a, part M a = part M r → (a ∈ T ↔ a ∈ S)) ∧ across M T ⊂ across M S := by
  obtain ⟨s,hs,his,hjs⟩ := bridge h hn
  let t (v) := s v ↔ s r
  let T := univ.filter fun v => v ∈ S ↔ t v
  have mem (a) : a ∈ T ↔ (a ∈ S ↔ t a) := by simp [T]
  have excl : (i,j) ∉ across M T := by
    simp only [across,mem_filter,mem_univ,mem,t]
    tauto
  refine ⟨T,fun a he => by simp [mem,t,hs.constant he],?_,fun f => excl (f (mem_filter.mpr ⟨mem_univ _,h,by
    change ¬(i ∈ S ↔ j ∈ S); tauto⟩))⟩
  rintro ⟨a,b⟩ hp
  have ⟨hab,hne⟩ := (mem_filter.mp hp).2
  change ¬ (a ∈ T ↔ b ∈ T) at hne
  rw [mem,mem] at hne
  refine mem_filter.mpr ⟨mem_univ _,hab,?_⟩
  change ¬ (a ∈ S ↔ b ∈ S)
  intro heq
  have hdiff : ¬ (s a ↔ s b) := by unfold t at hne; tauto
  by_cases ha : s a
  · obtain ⟨rfl,rfl⟩ := hs hab ha (by tauto) h his hjs
    tauto
  · obtain ⟨rfl,rfl⟩ := hs hab.symm (by tauto) ha h his hjs
    tauto

theorem core_bridgeless (M : SimpleGraph V) : Bridgeless (core M) := by
  intro S i j hi hj hij
  let D := univ.filter fun T : Finset V => i ∈ T ∧ j ∉ T ∧ across M T ⊆ across M S
  have hne : D.Nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,hi,hj,Subset.rfl⟩⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image D (fun T => (across M T).card) hne
  obtain ⟨hit,hjt,hsub⟩ := (mem_filter.mp hT).2
  have hall {a b} (hab : M.Adj a b) (ha : a ∈ T) (hb : b ∉ T) : (core M).Adj a b := by
    apply internal.mpr
    refine ⟨hab,?_⟩
    by_contra hn
    obtain ⟨U,hu,hlt⟩ := reduce_cut T hab ha hb hn i
    have hju : j ∉ U := mt (hu j (internal.mp hij).2.symm).mp hjt
    exact (card_lt_card hlt).not_ge
      (hmin U (mem_filter.mpr ⟨mem_univ _,(hu i rfl).mpr hit,hju,hlt.1.trans hsub⟩))
  by_contra! hc
  have uniq {a b} (hab : M.Adj a b) (ha : a ∈ T) (hb : b ∉ T) : a = i ∧ b = j := by
    have he := hall hab ha hb
    have hh := (mem_filter.mp (hsub (show (a,b) ∈ across M T from
      mem_filter.mpr ⟨mem_univ _,hab,by change ¬ (a ∈ T ↔ b ∈ T); tauto⟩))).2.2
    change ¬ (a ∈ S ↔ b ∈ S) at hh
    by_cases ha' : a ∈ S
    · exact hc a ha' b (by tauto) he
    obtain ⟨rfl,rfl⟩ := hc b (by tauto) a ha' he.symm
    contradiction
  have ht : Thin M (fun i => i ∈ T) := by
    intro a b c d he ha hb hf hcS hd
    obtain ⟨rfl,rfl⟩ := uniq he ha hb
    exact (uniq hf hcS hd).imp Eq.symm Eq.symm
  exact hjt ((hij.2 _ ht).mp hit)

lemma degree (h : ¬ Plain (part M i)) : 2 ≤ (neigh (core M) i).card := by
  rw [plain_iff] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  obtain ⟨k,hk,b,_,he,hne⟩ := core_bridgeless M {i} i j (by simp) (by simp [hj.ne.symm]) hj
  rw [mem_singleton] at hk
  subst k
  have hn : b ≠ j := hne.resolve_left (not_not.mpr rfl)
  exact (card_pair hn).symm.trans_le (card_le_card
    (insert_subset (mem_neigh.mpr he) (singleton_subset_iff.mpr (mem_neigh.mpr hj))))

omit [DecidableEq V] in
lemma plain_degree (h : Plain (part M i)) :
    (neigh (prescribed M) (part M i)).card = (neigh M i).card := by
  have he : neigh (prescribed M) (part M i) = (neigh M i).image (part M) := by
    ext A
    constructor
    · intro ha
      obtain ⟨_,a,b,ha,hb,hab⟩ := mem_neigh.mp ha
      obtain rfl := h a i ha rfl
      exact mem_image.mpr ⟨b,mem_neigh.mpr hab,hb⟩
    · intro ha
      obtain ⟨a,hma,rfl⟩ := mem_image.mp ha
      exact mem_neigh.mpr (collapse M (mem_neigh.mp hma) (fun hh =>
        (mem_neigh.mp hma).ne (h i a rfl hh.symm)))
  rw [he]
  refine card_image_of_injOn ?_
  intro a ha b hb hpart
  exact (unique (mem_neigh.mp ha) (fun hh => (mem_neigh.mp ha).ne (h i a rfl hh.symm))
    (mem_neigh.mp hb) rfl hpart.symm).2

end Gap.Contraction
