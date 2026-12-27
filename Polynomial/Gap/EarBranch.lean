import Gap.EarCore

/-! # Contracting an arbitrary reached set

The block found by minimizing a collapse is nonseparable, and all
boundary labels are preserved. A two-site cut hypothesis at members
suffices to obtain two distinct ports in the block.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {K D : Finset V} {f : V → V} {side : E → Bool}

abbrev raiseSide (L : Ends V E) (K D : Finset V) (side : E → Bool) (e : Live L K D) := side e.val

lemma Collapse.liftEdge (h : Collapse L K D f) {i j} (hi : i ∈ D)
    (hj : j ∈ D ∨ j ∉ K) (ha : (graph L).Adj i j) :
    (graph (core L K D)).Adj (view D i) (view D j) := by
  obtain ⟨hn,e,he⟩ := ha
  obtain ⟨d,_,hd⟩ := to_core he hi (h.sub hi) hj
  rw [view_mem hi]
  exact ⟨fun eq => hn (view_some.mp eq.symm).symm,d,hd⟩

lemma Collapse.proper (h : Collapse L K D f) (hr : Request L K side) :
    Proper (core L K D) none (raiseSide L K D side) := by
  intro b
  obtain ⟨e,⟨i,hi,j,hj,he⟩,hb⟩ := hr b
  have hd := h.exterior _ hi _ hj ⟨ne_of_mem_of_not_mem hi hj,e,he⟩
  obtain ⟨d,rfl,hh⟩ := to_core he hd hi (.inr hj)
  rw [view_none.mpr (mt (fun hm => h.sub hm) hj)] at hh
  exact ⟨d,hb,by unfold Ends.joins at hh; tauto⟩

lemma Collapse.constant (h : Collapse L K D f) (hk : Cohesive (graph L) K)
    (c : Option ↥D → Prop)
    (hc : ∀ u v, (graph (core L K D)).Adj u v → u ≠ none → v ≠ none → (c u ↔ c v))
    (i j : ↥D) : c (some i) ↔ c (some j) := by
  suffices hs : ∀ i j : ↥D, c (some i) → c (some j) from ⟨hs i j,hs j i⟩
  intro i j hi
  by_contra hj
  obtain ⟨x,hx,hs,y,hy,ht,ha⟩ := h.cohesive hk (D.filter fun u => c (view D u))
    ⟨i,i.property,mem_filter.mpr ⟨i.property,by rwa [view_mem i.property]⟩⟩
    ⟨j,j.property,fun hm => hj (by simpa [view_mem j.property] using (mem_filter.mp hm).2)⟩
  exact ht (mem_filter.mpr ⟨hy,(hc _ _ (h.liftEdge hx (.inl hy) ha)
    (by simp [hx]) (by simp [hy])).mp (mem_filter.mp hs).2⟩)

lemma Block.nonseparable (h : Block L K D f) (hk : Cohesive (graph L) K)
    (hl : ∀ e, L.a e ≠ L.b e) (hr : Request L K side) :
    Nonseparable (core L K D) := by
  let G := graph (core L K D)
  refine ⟨core_loopless hl,?_,two_iff.mpr ?_⟩
  · obtain ⟨e,⟨i,hi,j,hj,he⟩,_⟩ := hr true
    have ha : (graph L).Adj i j := ⟨ne_of_mem_of_not_mem hi hj,e,he⟩
    have hd := h.exterior _ hi _ hj ha
    have hu := h.liftEdge hd (.inr hj) ha
    rw [view_mem hd,view_none.mpr (mt (fun hm => h.sub hm) hj)] at hu
    have hr' (u) : G.Reachable none u := by
      cases u with
      | none => exact .rfl
      | some v =>
        refine (h.constant hk (G.Reachable none) ?_ ⟨i,hd⟩ v).mp hu.symm.reachable
        exact fun _ _ he _ _ => ⟨fun hh => hh.trans he.reachable,fun hh => hh.trans he.symm.reachable⟩
    exact ⟨fun u v => (hr' u).symm.trans (hr' v)⟩
  intro r c hc
  have hc' (u v) (ha : G.Adj u v) (hu : u ≠ r) (hv : v ≠ r) : c u ↔ c v := by
    obtain ⟨_,e,he⟩ := ha
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hc _ hu hv
    exact (hc _ hv hu).symm
  cases r with
  | none =>
    rintro (_|i) (_|j) hi hj <;> first | contradiction | exact h.constant hk c hc' i j
  | some q =>
    have hs (u) (hu : u ≠ some q) : c u ↔ c none := by
      cases u with
      | none => rfl
      | some v =>
        by_contra he
        let S := D.filter fun x => x ≠ q.val ∧ ¬(c (view D x) ↔ c none)
        have hv : v.val ∈ S := mem_filter.mpr ⟨v.property,
          fun hh => hu (congrArg some (Subtype.ext hh)),by rwa [view_mem v.property]⟩
        obtain ⟨i,hi,j,hj,hne,hj',ha⟩ := h.escape q q.property S (filter_subset _ _)
          ⟨_,hv⟩ (by simp [S])
        obtain ⟨hi',hir,hc0⟩ := mem_filter.mp hi
        apply hc0
        refine (hc' _ _ (h.liftEdge hi' hj' ha) (mt view_some.mp hir) (mt view_some.mp hne)).trans ?_
        rcases hj' with hm|hm
        · by_contra hh
          exact hj (mem_filter.mpr ⟨hm,hne,hh⟩)
        rw [view_none.mpr (mt (fun hv => h.sub hv) hm)]
    exact fun i j hi hj => (hs i hi).trans (hs j hj).symm

end Gap.Ear
