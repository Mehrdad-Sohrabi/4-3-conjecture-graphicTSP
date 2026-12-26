import Gap.AdaptiveMarkedEasy
import Gap.SourceWiring

/-! # Reduction from a member of the cover to the physical ring problem -/
noncomputable section
namespace Gap.Adaptive.Member
open Finset Labelled Terminal Source Slots Shore Lines Contraction Ear.Wiring
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} {k : C.Piece} {p a : ↥(fiber k)}

def red (C : Cover G) (k : C.Piece) : SimpleGraph ↥(fiber k) :=
  C.F.induce (↑(fiber k) : Set V)

lemma stays {i : ↥(fiber k)} {j : V} (h : C.F.Reachable i.val j) : j ∈ fiber k :=
  mem_fiber.mpr ((C.ring_together h).symm.trans (mem_fiber.mp i.property))

lemma reach {i j : ↥(fiber k)} :
    (red C k).Reachable i j ↔ C.F.Reachable i.val j.val := by
  rw [SimpleGraph.reachable_iff_reflTransGen,SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact .tail ih he
  intro h
  have key (w) (hw : Relation.ReflTransGen C.F.Adj i.val w) (hm : w ∈ fiber k) :
      Relation.ReflTransGen (red C k).Adj i ⟨w,hm⟩ := by
    induction hw with
    | refl => exact .refl
    | tail hh he ih =>
      exact .tail (ih (stays (i:=i) (by rw [SimpleGraph.reachable_iff_reflTransGen]; exact hh))) he
  exact key _ h j.property

lemma degree (i : ↥(fiber k)) (hi : C.Corner i.val) : (neigh (red C k) i).card = 2 := by
  rw [← C.two_corner hi]
  apply card_bij (fun j _ => j.val)
  · intro j hj;have he := mem_neigh.mp hj;exact mem_neigh.mpr he
  · exact fun _ _ _ _ he => Subtype.ext he
  intro j hj
  have he := mem_neigh.mp hj
  exact ⟨⟨j,stays (i:=i) (mem_neigh.mp hj).reachable⟩,mem_neigh.mpr he,rfl⟩

lemma odd (i : ↥(fiber k)) (hi : C.Corner i.val) : Odd (orbit (red C k) i).card := by
  have h := Ring.odd_component C.rings.degrees C.rings.rigid hi
  have he : (orbit (red C k) i).card = (univ.filter (C.F.Reachable i.val)).card := by
    apply card_bij (fun j _ => j.val)
    · intro j hj;exact mem_filter.mpr ⟨mem_univ _,reach.mp (orbit_mem.mp hj)⟩
    · exact fun _ _ _ _ hh => Subtype.ext hh
    intro j hj
    have hm := (mem_filter.mp hj).2
    exact ⟨⟨j,stays (i:=i) hm⟩,orbit_mem.mpr (reach.mpr hm),rfl⟩
  rw [he]
  convert h using 3

theorem marked (hk : C.RingMember k) (hn : ¬ C.Exceptional k) (hpa : p ≠ a)
    (hnc : ∃ i, (neigh (inside k) i).card = 3)
    (hcorn : ∀ i : ↥(fiber k), C.Corner i.val → i ≠ p → i ≠ a → (neigh (inside k) i).card = 3)
    (haway : ∀ S : Finset ↥(fiber k), p ∉ S → a ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → d (inside k) S ≠ 2) :
    Marked (inside k) p a (corners C k) (red C k) := by
  have h₃ : 3 ≤ Fintype.card ↥(fiber k) := by
    obtain ⟨i,hi⟩ := hnc
    exact hi ▸ (card_le_univ _)
  have hnp : ¬ Contraction.Plain k := fun h => hpa (Subtype.ext (h _ _
      (mem_fiber.mp p.property) (mem_fiber.mp a.property)))
  have h₂ := member_twoConnected C.subcubic k
  have hs : Subcubic C.packing := C.subcubic
  refine ⟨Source.base (h₂.connected h₃) (h₂.bridgeless h₃),hs.part _,hpa,hnc,?_,
    fun i hi => hcorn i (mem_filter.mp hi).2,ring_triangle hk hn,haway,?_,?_,
    fun i hi => degree _ (mem_filter.mp hi).2,fun i hi => odd _ (mem_filter.mp hi).2⟩
  · intro i hd
    have hi : C.owner i.val = k := mem_fiber.mp i.property
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hh
    have h := C.noncorner (fun he => hnp (hi ▸ he)) hh
    rw [member_degree,h.2,h.1] at hd
    contradiction
  · intro i j he;exact inside_edge.mpr (C.red he)
  intro i j he
  exact mem_filter.mpr ⟨mem_univ _,j.val,mem_neigh.mpr (show C.F.Adj i.val j.val from he)⟩

end Gap.Adaptive.Member
