import Gap.QuotientCover
import Gap.Subcubic

/-!
# Internal graphs of the members

After deleting the bridges, a member of a subcubic graph cannot have
a cut vertex. Each nonempty side after such a deletion would require
two of the at most three incidences at that vertex.
-/
noncomputable section
namespace Gap.Contraction
open Finset Slots
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {M : SimpleGraph V}

private lemma crossing {H : SimpleGraph V} {S : Finset V} {x y : V} (h : H.Reachable x y)
    (hx : x ∈ S) (hy : y ∉ S) : ∃ i ∈ S, ∃ j ∉ S, H.Adj i j := by
  by_contra! hc
  apply hy
  clear hy
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ he ih => exact by_contra fun h => hc _ ih _ h he

private lemma two_neighbors {r : V} {S : Finset V} {x : V} (hx : x ∈ S) (hr : r ∉ S)
    (h : part M x = part M r)
    (hc : ∀ i ∈ S, ∀ j ∉ S, (core M).Adj i j → j = r) :
    2 ≤ (neigh M r ∩ S).card := by
  obtain ⟨i,hi,j,hj,he⟩ := crossing (same.mp h) hx hr
  obtain rfl := hc _ hi _ hj he
  obtain ⟨a,ha,b,hb,hf,hne⟩ := core_bridgeless M S i _ hi hj he
  obtain rfl := hc _ ha _ hb hf
  have hi' := mem_inter.mpr ⟨mem_neigh.mpr he.1.symm,hi⟩
  have ha' := mem_inter.mpr ⟨mem_neigh.mpr hf.1.symm,ha⟩
  exact (card_pair (hne.resolve_right (not_not.mpr rfl))).symm.trans_le
    (card_le_card (insert_subset ha' (singleton_subset_iff.mpr hi')))

lemma member_cut (hc : Subcubic M) {x r y : V}
    (h : part M x = part M r) (g : part M y = part M r)
    (S : Finset V) (hx : x ∈ S) (hr : r ∉ S) (hy : y ∉ S) (hne : y ≠ r) :
    ∃ i ∈ S, ∃ j ∉ S, j ≠ r ∧ (core M).Adj i j := by
  by_contra! hn
  let T := Sᶜ.erase r
  have hy' : y ∈ T := mem_erase.mpr ⟨hne,mem_compl.mpr hy⟩
  have hS := two_neighbors hx hr h (fun i hi j hj he =>
    by_contra fun hh => hn i hi j hj hh he)
  have hT : 2 ≤ (neigh M r ∩ T).card := by
    apply two_neighbors hy' (notMem_erase _ _) g
    intro i hi j hj he
    by_contra h
    have hj' : j ∈ S := by_contra fun hu => hj (mem_erase.mpr ⟨h,mem_compl.mpr hu⟩)
    exact hn j hj' i (mem_compl.mp (mem_erase.mp hi).2) (mem_erase.mp hi).1 he.symm
  have hd : Disjoint (neigh M r ∩ S) (neigh M r ∩ T) := disjoint_left.mpr fun _ hi hj =>
    mem_compl.mp (mem_erase.mp (mem_inter.mp hj).2).2 (mem_inter.mp hi).2
  have hl := (card_le_card (union_subset (inter_subset_left (s₂:=S))
    (inter_subset_left (s₂:=T)))).trans (show (neigh M r).card ≤ 3 from hc r)
  rw [card_union_of_disjoint hd] at hl
  omega

abbrev inside (A : Member M) := Blocks.part M (fiber A)

omit [DecidableEq V] in
lemma inside_edge {A : Member M} {i j : ↥(fiber A)} :
    (inside A).Adj i j ↔ (core M).Adj i.val j.val :=
  Iff.trans (by
    have h := (mem_fiber.mp i.property).trans (mem_fiber.mp j.property).symm
    exact ⟨fun he => ⟨he,h⟩,fun he => he.1⟩) internal.symm

lemma member_twoConnected (hc : Subcubic M) (A : Member M) : TwoConnected (inside A) := by
  rintro r S hr ⟨x,hx⟩ ⟨y,hy,hne⟩
  let T := S.image Subtype.val
  have mem (v : ↥(fiber A)) : v.val ∈ T ↔ v ∈ S := by simp [T]
  have eq (v : ↥(fiber A)) := (mem_fiber.mp v.property).trans (mem_fiber.mp r.property).symm
  obtain ⟨i,hi,j,hj,hne,he⟩ := member_cut hc (eq x) (eq y) T ((mem x).mpr hx)
    (mt (mem r).mp hr) (mt (mem y).mp hy) (fun he => hne (Subtype.ext he))
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  have hj' : j ∈ fiber A := mem_fiber.mpr
    ((internal.mp he).2.symm.trans (mem_fiber.mp v.property))
  exact ⟨v,hv,⟨j,hj'⟩,mt (mem _).mpr hj,fun e => hne (congrArg Subtype.val e),he.1⟩

omit [DecidableEq V] in
lemma member_degree (A : Member M) (v : ↥(fiber A)) :
    (neigh (inside A) v).card = (neigh (core M) v.val).card := by
  have eq : (neigh (inside A) v).image Subtype.val = neigh (core M) v.val := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_neigh.mpr (inside_edge.mp (mem_neigh.mp hj))
    · intro hi
      have h := mem_neigh.mp hi
      have hm := mem_fiber.mpr ((internal.mp h).2.symm.trans (mem_fiber.mp v.property))
      exact mem_image.mpr ⟨⟨i,hm⟩,mem_neigh.mpr h.1,rfl⟩
  exact (card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg card eq)

end Gap.Contraction
