import Gap.EarChoose

/-! # Constructing the block at the reached set

The original vertices are members and the original labels are physical
edges. In a component K of the unreached graph, minimize the image of
a retraction collapsing only parts attached at a single member. Its
image D, together with the contracted reached set, is a block.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {K D : Finset V} {f : V → V}

def boundary (L : Ends V E) (K : Finset V) (e : E) :=
  ∃ u ∈ K, ∃ v ∉ K, L.joins e u v

def Request (L : Ends V E) (K : Finset V) (side : E → Bool) : Prop :=
  ∀ b, ∃ e, boundary L K e ∧ side e = b

structure Collapse (L : Ends V E) (K D : Finset V) (f : V → V) : Prop where
  sub : D ⊆ K
  onto : ∀ i ∈ K, f i ∈ D
  fixes : ∀ i ∈ D, f i = i
  exterior : ∀ i ∈ K, ∀ j ∉ K, (graph L).Adj i j → i ∈ D
  common : ∀ i ∈ K, ∀ j ∈ K, (graph L).Adj i j → f i ≠ f j → i ∈ D

structure Block (L : Ends V E) (K D : Finset V) (f : V → V) : Prop extends Collapse L K D f where
  minimal : ∀ D' g, Collapse L K D' g → D.card ≤ D'.card

theorem block [Fintype V] (L : Ends V E) (K : Finset V) : ∃ D f, Block L K D f := by
  let P (D) := ∃ f, Collapse L K D f
  have hs : P K := ⟨id,Subset.rfl,fun _ h => h,fun _ _ => rfl,
    fun _ h _ _ _ => h,fun _ h _ _ _ _ => h⟩
  obtain ⟨D,hd,hmin⟩ := exists_min_image (univ.filter P) card ⟨K,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨f,hf⟩ := (mem_filter.mp hd).2
  exact ⟨D,f,hf,fun D' g hg => hmin _ (mem_filter.mpr ⟨mem_univ _,g,hg⟩)⟩

lemma Collapse.cohesive (h : Collapse L K D f) (hk : Cohesive (graph L) K) :
    Cohesive (graph L) D := by
  intro S
  rintro ⟨i,hi,his⟩ ⟨j,hj,hjs⟩
  obtain ⟨x,hx,hxs,y,hy,hys,hxy⟩ := hk (K.filter fun u => f u ∈ S)
    ⟨i,h.sub hi,mem_filter.mpr ⟨h.sub hi,by rwa [h.fixes _ hi]⟩⟩
    ⟨j,h.sub hj,by simp [h.sub hj,h.fixes j hj,hjs]⟩
  have ha := (mem_filter.mp hxs).2
  have hb : f y ∉ S := fun hf => hys (mem_filter.mpr ⟨hy,hf⟩)
  have hn := ne_of_mem_of_not_mem ha hb
  have hx' := h.common _ hx _ hy hxy hn
  have hy' := h.common _ hy _ hx hxy.symm hn.symm
  exact ⟨x,hx',by rwa [← h.fixes _ hx'],y,hy',by rwa [← h.fixes _ hy'],hxy⟩

/- A part of the core missing q cannot be cut off from the outside by q. -/
lemma Block.escape (h : Block L K D f) (q) (hq : q ∈ D) (S : Finset V)
    (hs : S ⊆ D) (hn : S.Nonempty) (hqs : q ∉ S) :
    ∃ i ∈ S, ∃ j ∉ S, j ≠ q ∧ (j ∈ D ∨ j ∉ K) ∧ (graph L).Adj i j := by
  by_contra! hno
  let g (v) := if f v ∈ S then q else f v
  have hr (i j) (hi : i ∈ D) (hj : j ∈ D) (ha : (graph L).Adj i j)
      (hne : g i ≠ g j) : i ∉ S := by
    intro hh
    simp only [g,h.fixes _ hi,h.fixes _ hj,hh,ite_true] at hne
    by_cases hu : j ∈ S
    · simp [hu] at hne
    have hv : j ≠ q := by intro e;subst j;simp [hqs] at hne
    exact hno i hh j hu hv (.inl hj) ha
  have hc : Collapse L K (D \ S) g := by
    refine ⟨sdiff_subset.trans h.sub,?_,?_,?_,?_⟩
    · intro i hi
      unfold g
      split
      · exact mem_sdiff.mpr ⟨hq,hqs⟩
      · exact mem_sdiff.mpr ⟨h.onto _ hi,by assumption⟩
    · intro i hi
      obtain ⟨hi',hsi⟩ := mem_sdiff.mp hi
      simp [g,h.fixes _ hi',hsi]
    · intro i hi j hj ha
      refine mem_sdiff.mpr ⟨h.exterior _ hi _ hj ha,fun hh => ?_⟩
      exact hno i hh j (mt (fun hs' => h.sub (hs hs')) hj)
        (ne_of_mem_of_not_mem (h.sub hq) hj).symm (.inr hj) ha
    · intro i hi j hj ha hne
      have hf : f i ≠ f j := fun he => hne (by simp [g,he])
      have hi' := h.common _ hi _ hj ha hf
      have hj' := h.common _ hj _ hi ha.symm hf.symm
      exact mem_sdiff.mpr ⟨hi',hr _ _ hi' hj' ha hne⟩
  have hm := h.minimal _ _ hc
  rw [card_sdiff_of_subset hs] at hm
  have := card_pos.mpr hn
  have := card_le_card hs
  omega

def view (D : Finset V) (u : V) : Option ↥D :=
  if h : u ∈ D then some ⟨u,h⟩ else none

@[simp] lemma view_mem {u : V} (hu : u ∈ D) : view D u = some ⟨u,hu⟩ :=
  dite_eq_left hu
@[simp] lemma view_none {u : V} : view D u = none ↔ u ∉ D := by simp [view]
@[simp] lemma view_some {u : V} {q : ↥D} : view D u = some q ↔ u = q.val := by
  by_cases h : u ∈ D
  · simp [h,Subtype.ext_iff]
  · simp [view,h,ne_of_mem_of_not_mem q.property h |>.symm]

def live (L : Ends V E) (K D : Finset V) (e : E) : Prop :=
  (L.a e ∈ K ∨ L.b e ∈ K) ∧ (L.a e ∈ K → L.a e ∈ D) ∧ (L.b e ∈ K → L.b e ∈ D)

abbrev Live (L : Ends V E) (K D : Finset V) := {e // live L K D e}

def core (L : Ends V E) (K D : Finset V) : Ends (Option ↥D) (Live L K D) :=
  ⟨fun e => view D (L.a e.val),fun e => view D (L.b e.val)⟩

lemma to_core {e : E} {u v : V} (h : L.joins e u v)
    (hu : u ∈ D) (huk : u ∈ K) (hv : v ∈ D ∨ v ∉ K) :
    ∃ d : Live L K D, d.val = e ∧ (core L K D).joins d (some ⟨u,hu⟩) (view D v) := by
  have hl : live L K D e := by unfold live; unfold Ends.joins at h; grind
  exact ⟨⟨e,hl⟩,rfl,by unfold Ends.joins at *; simp only [core]; have := view_mem hu; grind⟩

lemma core_loopless (hl : ∀ e, L.a e ≠ L.b e) (d : Live L K D) :
    (core L K D).a d ≠ (core L K D).b d := by
  obtain ⟨h1,h2,h3⟩ := d.property
  change view D (L.a d.val) ≠ view D (L.b d.val)
  rcases h1 with h|h
  · rw [view_mem (h2 h)]
    exact fun he => hl _ (view_some.mp he.symm).symm
  rw [view_mem (h3 h)]
  exact fun he => hl _ (view_some.mp he)

end Gap.Ear
