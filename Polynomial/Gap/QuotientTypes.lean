import Gap.QuotientBlocks

/-!
# Exceptional, paid, ordinary, plain and ring members

The exceptional component is exactly a fiber of the contraction. Its
cycle is supplied with physical sites. Away from those pieces the
original cover conditions transfer to every ordinary member.
-/
noncomputable section
namespace Gap.Cover
open Finset Slots Contraction RingLines
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (C : Cover G) {v w : V} {A : C.Piece}

def Exceptional (A : C.Piece) := ∃ v, C.owner v = A ∧ Exception C.U C.F v

def PaidFour (A : C.Piece) := ∃ v a b c, fiber A = {v,a,b,c} ∧
  v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  G.Adj v a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c v ∧ v ∈ centers C.U C.F

def Ordinary (A : C.Piece) := Slots.Closed C.m (fiber A) ∧ Disjoint (fiber A) C.P ∧
  (∀ i ∈ fiber A, ∀ j ∈ fiber A, PairSafe G i j) ∧
  (∀ i ∈ fiber A, ∀ j ∈ fiber A, ∀ k ∈ fiber A, j ∈ kept C.m i →
    k ∈ kept C.m j → i ∉ kept C.m k)

lemma triangle_neighbors (h : Exception C.U C.F v) {a b : V}
    (ha : C.U.Adj v a) (hb : C.U.Adj v b) : C.owner a = C.owner b := by
  by_cases he : a = b
  · rw [he]
  exact C.ring_together (h.2 a (mem_neigh.mpr ha) b (mem_neigh.mpr hb) he).reachable

lemma exception_owner (h : Exception C.U C.F v) (hw : C.U.Adj v w) :
    C.owner v = C.owner w := by
  have hn : ¬ C.Corner v := by
    rintro ⟨j,hj⟩
    have := C.corner v j (mem_neigh.mp hj)
    rw [h.1] at this
    omega
  have hm : (C.m v).card = 2 := by
    rw [C.full.card,h.1,capacity,ite_eq_right (show ¬(neigh C.F v).Nonempty from hn)]
    decide
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hm
  have ha : a ∈ C.m v := by simp [he]
  have hb : b ∈ C.m v := by simp [he]
  have hk {i j} (hi : i ∈ C.m v) (hj : j ∈ C.m v) (hne : i ≠ j) :
      C.packing.Adj v i := by
    have ht := h.2 i (C.full.subset _ hi) j (C.full.subset _ hj) hne
    have hc := C.cap_corner (i:=i) ⟨j,mem_neigh.mpr ht⟩
    have eq : C.m i = neigh C.U i := by
      apply eq_of_subset_of_card_le (C.full.subset i)
      rw [C.full.card,hc,min_eq_right (C.corner _ _ ht)]
    have hadj := (mem_neigh.mp (C.full.subset _ hi)).symm
    exact .inl (mem_kept.mpr ⟨hi,by rw [eq]; exact mem_neigh.mpr hadj⟩)
  have hu := mem_neigh.mp (C.full.subset _ ha)
  have hv := mem_neigh.mp (C.full.subset _ hb)
  refine Eq.trans ?_ (C.triangle_neighbors h hu hw)
  by_contra hne
  exact hab (Contraction.unique (hk ha hb hab) hne (hk hb ha hab.symm) rfl
    (C.triangle_neighbors h hv hu)).2

lemma exceptional_fiber (h : Exception C.U C.F v) :
    ∃ a b c, fiber (C.owner v) = {v,a,b,c} ∧
      v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      C.U.Adj v a ∧ C.F.Adj a b ∧ C.F.Adj b c ∧ C.U.Adj c v ∧
      Forest.Closed C.packing (fiber (C.owner v)) := by
  have hd : DegreeTwo C.F := fun i => by rcases C.rings.degrees i with hi|hi <;> omega
  obtain ⟨a,b,c,h1,h2,h3,h4,h5,h6,ha,hb,hc,hv,hcl,_⟩ := paid_four_cycle hd C.corner h
  have closed : Forest.Closed C.packing {v,a,b,c} := by
    intro i hi j hij
    exact hcl i hi j (Or.imp (fun h => retained_le C h) id hij)
  have all : ∀ i, (core C.packing).Reachable v i → i ∈ ({v,a,b,c} : Finset V) := by
    intro i hi
    rw [SimpleGraph.reachable_iff_reflTransGen] at hi
    induction hi with
    | refl => simp
    | tail _ hx ih => exact closed _ ih _ hx.1
  have eq : fiber (C.owner v) = {v,a,b,c} := by
    ext i
    constructor
    · exact fun hi => all i (same.mp (mem_fiber.mp hi).symm)
    · intro hi
      apply mem_fiber.mpr
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · rfl
      · exact (C.exception_owner h ha).symm
      · exact (C.ring_together hb.symm.reachable).trans (C.exception_owner h ha).symm
      · exact (C.exception_owner h hv.symm).symm
  exact ⟨a,b,c,eq,h1,h2,h3,h4,h5,h6,ha,hb,hc,hv,eq.symm ▸ closed⟩

lemma exceptional_cycle (h : C.Exceptional A) :
    C.PaidFour A ∧ Forest.Closed C.packing (fiber A) := by
  obtain ⟨v,rfl,hv⟩ := h
  obtain ⟨a,b,c,eq,h1,h2,h3,h4,h5,h6,ha,hb,hc,hd,hcl⟩ := C.exceptional_fiber hv
  exact ⟨⟨v,a,b,c,eq,h1,h2,h3,h4,h5,h6,C.host ha,C.rings.host hb,C.rings.host hc,
    C.host hd,mem_filter.mpr ⟨mem_univ _,hv⟩⟩,hcl⟩

lemma unaffected (hn : ¬ C.Exceptional A) (hw : w ∈ fiber A) : w ∉ removed C.U C.F := by
  intro h
  obtain ⟨v,hv,he⟩ := (mem_filter.mp h).2
  have eq : C.owner v = C.owner w := by
    rcases he with rfl|he
    · rfl
    exact C.exception_owner hv he
  exact hn ⟨v,eq.trans (mem_fiber.mp hw),hv⟩

/-- Piece types required by the pricing step. -/
theorem classify (A : C.Piece) :
    (C.Exceptional A ∧ C.PaidFour A ∧ Forest.Closed C.packing (fiber A)) ∨
    (¬ C.Exceptional A ∧
      (Contraction.Plain A ∨ C.RingMember A ∨
        (Slots.Closed C.m (fiber A) ∧ ¬ Disjoint (fiber A) C.P) ∨ C.Ordinary A)) := by
  by_cases hx : C.Exceptional A
  · exact .inl ⟨hx,C.exceptional_cycle hx⟩
  refine .inr ⟨hx,?_⟩
  by_cases hp : Contraction.Plain A
  · exact .inl hp
  by_cases hr : C.RingMember A
  · exact .inr (.inl hr)
  have hc := C.cycle_piece hp hr
  by_cases hd : Disjoint (fiber A) C.P
  · exact .inr (.inr (.inr ⟨hc,hd,C.ordinary _ hc hd⟩))
  exact .inr (.inr (.inl ⟨hc,hd⟩))

end Gap.Cover
