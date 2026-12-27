import Gap.SourceLeaf

/-!
# The two-terminal graph retained at an exceptional branch

Edges between its interior and the rest of the physical graph can
only leave through p or along the edge xc. All cuts away from both
terminals lift unchanged.
-/
noncomputable section
namespace Gap.Source.Leaf
open Finset Slots Lines Shore Blocks
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p a c x : V} {C Y : Finset V} {eff : V → Prop}

theorem neighbours (G : SimpleGraph V) (A : Finset V) (i : ↥A) :
    (neigh (part G A) i).card = (neigh G i.val ∩ A).card := by
  have eq : (neigh (part G A) i).image Subtype.val = neigh G i.val ∩ A := by
    ext j
    rw [mem_image,mem_inter]
    constructor
    · rintro ⟨j,hj,rfl⟩
      have hh := mem_neigh.mp hj
      exact ⟨mem_neigh.mpr hh,j.property⟩
    rintro ⟨hj,hA⟩
    have hh := mem_neigh.mp hj
    exact ⟨⟨j,hA⟩,mem_neigh.mpr hh,rfl⟩
  rw [← eq,card_image_of_injective _ Subtype.val_injective]

variable (h : Leaf G p c x Y)
include h
local notation "W" => (insert p Y)
local notation "K" => (part G W)

theorem port_degree : (neigh K (port p Y)).card = 2 := by
  rw [neighbours]
  have he : neigh G p ∩ W = neigh G p ∩ Y := by
    ext i; simp [mem_neigh]
  change (neigh G p ∩ W).card = 2
  rw [he,h.contacts]

theorem keep (i : V) (hi : i ∈ Y) (j : V) (he : G.Adj i j) :
    j ∈ W ∨ (i = x ∧ j = c) := by
  by_cases hj : j ∈ W
  · exact .inl hj
  have ho : j ∉ Y := fun h => hj (mem_insert_of_mem h)
  have hjp : j ≠ p := fun h => hj (mem_insert.mpr (.inl h))
  exact .inr (h.only j ho hjp i hi he.symm).symm

theorem tip_degree : (neigh K h.tip).card = 2 := by
  rw [neighbours]
  have hco : c ∉ W := by simp [h.before,h.distinct.symm]
  have eq : neigh G x ∩ W = (neigh G x).erase c := by
    ext i
    rw [mem_inter,mem_erase,mem_neigh]
    exact ⟨fun ⟨he,hi⟩ => ⟨ne_of_mem_of_not_mem hi hco,he⟩,fun ⟨hne,he⟩ =>
      ⟨he,(h.keep _ h.after i he).resolve_right (fun hh => hne hh.2)⟩⟩
  change (neigh G x ∩ W).card = 2
  rw [eq,card_erase_of_mem (mem_neigh.mpr h.head.symm),h.degree]

theorem other_degree (i : ↥W) (hi : i ≠ port p Y) (hx : i ≠ h.tip) :
    (neigh K i).card = (neigh G i.val).card := by
  rw [neighbours,inter_eq_left.mpr]
  have hy := (mem_insert.mp i.property).resolve_left (fun he => hi (Subtype.ext he))
  exact fun j hj => (h.keep _ hy _ (mem_neigh.mp hj)).resolve_right (fun h => hx (Subtype.ext h.1))

theorem cut (S : Finset ↥W) (hp : port p Y ∉ S) :
    d (breakAt G c x) (S.image Subtype.val) = d K S := by
  let T := S.image Subtype.val
  have mem (i : ↥W) : i.val ∈ T ↔ i ∈ S := by simp [T]
  have ho (i : ↥W) (hi : i ∈ S) : i.val ∈ Y :=
    (mem_insert.mp i.property).resolve_left fun h => hp ((Subtype.ext h : i = port p Y) ▸ hi)
  have hco : c ∉ W := by simp [h.before,h.distinct.symm]
  unfold d Gap.cut
  rw [sum_image Subtype.val_injective.injOn]
  apply sum_congr rfl
  intro i hi
  have hx (j : V) (hj : j ∉ W) : m (breakAt G c x) i.val j = 0 := by
    apply ite_eq_right
    intro he
    obtain ⟨h₁,h₂⟩ := (h.keep _ (ho i hi) _ he.1).resolve_left hj
    exact he.2.2 ⟨h₁,h₂⟩
  apply Blocks.sum_carry _ _ _ _ (fun j => by rw [mem_compl,mem_compl]; exact not_congr (mem _).symm) hx
  intro j
  have hic := ne_of_mem_of_not_mem i.property hco
  have hjc := ne_of_mem_of_not_mem j.property hco
  simp [m,breakAt,part,hic,hjc]
  rfl

end Gap.Source.Leaf
