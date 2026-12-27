import Gap.RingLinesCharge

/-!
# Bridge components and the prescribed forest of Section 13

Delete the unique edge of every one-edge cut. The remaining components
are the members. A cut exposing a bridge descends to a cut of the members
and still exposes exactly that edge, with both physical sites determined.
-/
noncomputable section
namespace Gap.Contraction
open Finset Slots
open scoped Classical

variable {V : Type} {M G : SimpleGraph V} {i j : V}

/-- At most one edge points from the indicated shore to its complement. -/
def Thin (M : SimpleGraph V) (s : V → Prop) :=
  ∀ ⦃i j a b⦄, M.Adj i j → s i → ¬s j → M.Adj a b → s a → ¬s b → i = a ∧ j = b

lemma Thin.flip {s : V → Prop} (h : Thin M s) : Thin M (fun i => ¬ s i) := by
  intro i j a b hij hi hj hab ha hb
  exact (h hij.symm (not_not.mp hj) hi hab.symm (not_not.mp hb) ha).symm

def core (M : SimpleGraph V) : SimpleGraph V where
  Adj i j := M.Adj i j ∧ ∀ s, Thin M s → (s i ↔ s j)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun s hs => (h.2 s hs).symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

abbrev Member (M : SimpleGraph V) := (core M).ConnectedComponent

def part (M : SimpleGraph V) (i : V) : Member M := (core M).connectedComponentMk i

lemma onto (M : SimpleGraph V) : Function.Surjective (part M) :=
  fun A => SimpleGraph.ConnectedComponent.ind (fun i => ⟨i,rfl⟩) A

lemma same : part M i = part M j ↔ (core M).Reachable i j :=
  ⟨SimpleGraph.ConnectedComponent.exact,SimpleGraph.ConnectedComponent.sound⟩

lemma Thin.constant {s : V → Prop} (hs : Thin M s) (h : part M i = part M j) :
    s i ↔ s j := by
  have hr := same.mp h
  clear h
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | tail _ he ih => exact ih.trans (he.2 _ hs)

lemma internal : (core M).Adj i j ↔ M.Adj i j ∧ part M i = part M j :=
  ⟨fun h => ⟨h.1,same.mpr h.reachable⟩,fun h => ⟨h.1,fun _ hs => hs.constant h.2⟩⟩

lemma bridge (h : M.Adj i j) (hn : part M i ≠ part M j) :
    ∃ s, Thin M s ∧ s i ∧ ¬s j := by
  by_contra! hc
  apply hn
  apply same.mpr
  have he : (core M).Adj i j := by
    refine ⟨h,fun s hs => ⟨hc _ hs,?_⟩⟩
    exact fun hj => by_contra fun hi => hc _ hs.flip hi hj
  exact he.reachable

/-- Forget parallel labels only for the purpose of growing a tree. -/
def graph (M G : SimpleGraph V) : SimpleGraph (Member M) where
  Adj A B := A ≠ B ∧ ∃ i j, part M i = A ∧ part M j = B ∧ G.Adj i j
  symm := ⟨by
    rintro A B ⟨hne,i,j,hi,hj,h⟩
    exact ⟨hne.symm,j,i,hj,hi,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev prescribed (M : SimpleGraph V) := graph M M

lemma graph_mono (h : M ≤ G) : prescribed M ≤ graph M G := by
  rintro A B ⟨hne,i,j,hi,hj,he⟩
  exact ⟨hne,i,j,hi,hj,h he⟩

lemma collapse (M : SimpleGraph V) (h : G.Adj i j) (hn : part M i ≠ part M j) :
    (graph M G).Adj (part M i) (part M j) := ⟨hn,i,j,rfl,rfl,h⟩

lemma connected (M : SimpleGraph V) (h : G.Connected) : (graph M G).Connected := by
  obtain ⟨i⟩ := h.nonempty
  have : Nonempty (Member M) := ⟨part M i⟩
  constructor
  intro A B
  obtain ⟨u,rfl⟩ := onto M A
  obtain ⟨v,rfl⟩ := onto M B
  have hr := h u v
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact .rfl
  | @tail a b _ he ih =>
    by_cases hn : part M a = part M b
    · rwa [← hn]
    exact ih.trans (collapse M he hn).reachable

/-- Physical sites on a prescribed edge are unique, even with parallels
in the host graph. -/
lemma unique (h : M.Adj i j) (hn : part M i ≠ part M j)
    {a b} (he : M.Adj a b) (ha : part M a = part M i) (hb : part M b = part M j) :
    i = a ∧ j = b := by
  obtain ⟨s,hs,hi,hj⟩ := bridge h hn
  exact hs h hi hj he ((hs.constant ha).mpr hi) (fun h => hj ((hs.constant hb).mp h))

lemma thin_prescribed {A B} (he : (prescribed M).Adj A B) :
    ∃ s, Thin (prescribed M) s ∧ s A ∧ ¬s B := by
  obtain ⟨hne,i,j,rfl,rfl,h⟩ := he
  obtain ⟨s,hs,hi,hj⟩ := bridge h hne
  let t (A : Member M) := ∃ i, part M i = A ∧ s i
  have ht (i : V) : t (part M i) ↔ s i := by
    constructor
    · rintro ⟨j,hj,h⟩
      exact (hs.constant hj).mp h
    · exact fun h => ⟨i,rfl,h⟩
  refine ⟨t,?_,(ht i).mpr hi,mt (ht j).mp hj⟩
  rintro _ _ _ _ ⟨_,a,b,rfl,rfl,hab⟩ ha hb ⟨_,c,d,rfl,rfl,hcd⟩ hc hd
  obtain ⟨rfl,rfl⟩ := hs hab ((ht a).mp ha) (mt (ht b).mpr hb)
    hcd ((ht c).mp hc) (mt (ht d).mpr hd)
  exact ⟨rfl,rfl⟩

variable [Fintype V] [DecidableEq V]

/-- In a graph where every edge has a witnessing cut, one can find a
leaf or an isolate avoiding an arbitrarily specified vertex. -/
private lemma other_leaf (h : ∀ ⦃i j⦄, M.Adj i j → ∃ s, Thin M s ∧ s i ∧ ¬s j)
    (A : Finset V) (r : V) (hr : r ∈ A) (hn : ∃ v ∈ A, v ≠ r) :
    ∃ v ∈ A, v ≠ r ∧ ((neigh M v) ∩ A).card ≤ 1 := by
  induction A using Finset.strongInductionOn generalizing r with
  | _ A ih =>
    by_cases hed : ∃ a ∈ A, ∃ b ∈ A, M.Adj a b
    · obtain ⟨a,ha,b,hb,hab⟩ := hed
      obtain ⟨s,hs,hsa,hsb⟩ := h hab
      have orient : ∃ t, Thin M t ∧ ¬ t r ∧ ∃ i ∈ A, ∃ j ∈ A, M.Adj i j ∧ t i ∧ ¬t j := by
        by_cases ht : s r
        · exact ⟨_,hs.flip,not_not.mpr ht,b,hb,a,ha,hab.symm,hsb,not_not.mpr hsa⟩
        exact ⟨s,hs,ht,a,ha,b,hb,hab,hsa,hsb⟩
      obtain ⟨t,ht,htr,i,hi,j,hj,hij,hti,htj⟩ := orient
      let B := A.filter t
      have hi' : i ∈ B := mem_filter.mpr ⟨hi,hti⟩
      have hr' : r ∉ B := by simp [B,htr]
      have hsub : B ⊂ A := ⟨filter_subset _ _,fun h => hr' (h hr)⟩
      by_cases hn' : ∃ v ∈ B, v ≠ i
      · obtain ⟨v,hv,hne,hcard⟩ := ih B hsub i hi' hn'
        refine ⟨v,hsub.1 hv,ne_of_mem_of_not_mem hv hr',le_trans (card_le_card ?_) hcard⟩
        intro w hw
        obtain ⟨he,hw⟩ := mem_inter.mp hw
        refine mem_inter.mpr ⟨he,mem_filter.mpr ⟨hw,?_⟩⟩
        exact by_contra fun hh => hne (ht (mem_neigh.mp he) (mem_filter.mp hv).2 hh hij hti htj).1
      · have eq (w : V) (hw : w ∈ neigh M i ∩ A) : w = j := by
          obtain ⟨he,hw⟩ := mem_inter.mp hw
          have ho : ¬ t w := fun hw' => hn' ⟨w,mem_filter.mpr ⟨hw,hw'⟩,(mem_neigh.mp he).ne.symm⟩
          exact (ht (mem_neigh.mp he) hti ho hij hti htj).2
        exact ⟨i,hi,ne_of_mem_of_not_mem hi' hr',
          card_le_one.mpr fun _ hw _ hw' => (eq _ hw).trans (eq _ hw').symm⟩
    · obtain ⟨v,hv,hne⟩ := hn
      exact ⟨v,hv,hne,card_le_one.mpr fun w hw _ _ =>
        (hed ⟨v,hv,w,(mem_inter.mp hw).2,mem_neigh.mp (mem_inter.mp hw).1⟩).elim⟩

omit [DecidableEq V] in
theorem forest (M : SimpleGraph V) : Forest.Acyclic (prescribed M) := by
  rintro A ⟨r,hr⟩
  by_cases hn : ∃ v ∈ A, v ≠ r
  · obtain ⟨v,hv,_,hcard⟩ := other_leaf (M:=prescribed M) (fun _ _ h => thin_prescribed h) A r hr hn
    exact ⟨v,hv,hcard⟩
  exact ⟨r,hr,card_le_one.mpr fun w hw _ _ => (hn
    ⟨w,(mem_inter.mp hw).2,(mem_neigh.mp (mem_inter.mp hw).1).ne.symm⟩).elim⟩

end Gap.Contraction
