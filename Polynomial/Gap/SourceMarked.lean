import Gap.SourceHubStrict

/-! The minimum shore itself supplies an instance of the strict
three-terminal theorem in any order of its three boundary incidences. -/
noncomputable section
namespace Gap.Source.Minimal
open Finset Slots Shore Blocks Chains
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p x : V} {S : Finset V}
variable (h : Minimal G p x S)
include h

def enum : Fin 3 ≃ ↥(marks G p x S) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,h.three])).symm

def mark (k : Fin 3) : ↥S := (h.enum k).val

theorem mark_inj : Function.Injective h.mark := Subtype.val_injective.comp h.enum.injective

theorem mark_eq (k : Fin 3) : lost G p x S (h.mark k).val = 1 :=
  (mem_filter.mp (h.enum k).property).2

theorem mark_mem (i : ↥S) : lost G p x S i.val = 1 ↔ ∃ k, h.mark k = i := by
  constructor
  · intro he
    have hi : i ∈ marks G p x S := mem_filter.mpr ⟨mem_univ _,he⟩
    obtain ⟨k,hk⟩ := h.enum.surjective ⟨i,hi⟩
    exact ⟨k,congrArg Subtype.val hk⟩
  rintro ⟨k,rfl⟩
  exact h.mark_eq _

def node (k : Fin 3) : Node (fun i : ↥S => Core G p x i.val) :=
  ⟨h.mark k,h.core (h.mark k).property (by rw [h.mark_eq];decide)⟩

theorem price (A : Finset ↥S) :
    value (part G S) h.node A = capacity G p x (A.image Subtype.val) := by
  rw [h.inner_cut,add_comm,Chains.value]
  congr 1
  rw [← card_filter]
  have he : (univ.filter (fun k => (h.node k).val ∈ A)).image h.mark =
      A ∩ marks G p x S := by
    ext i
    simp only [node,mem_image,mem_filter,mem_univ,true_and,mem_inter,marks,h.mark_mem]
    grind
  rw [← he,card_image_of_injective _ h.mark_inj]

theorem hub : HubPiece (part G S) h.node := by
  have hinj : Function.Injective h.node := fun _ _ e => h.mark_inj (congrArg (fun j : Node (fun i : ↥S => Core G p x i.val) => j.val) e)
  refine ⟨hinj,?_,?_,?_⟩
  · intro i
    have eq : (∑ k, if h.node k = i then 1 else 0) = lost G p x S i.val.val := by
      by_cases he : lost G p x S i.val.val = 1
      · obtain ⟨k,hk⟩ := (h.mark_mem _).mp he
        have hh : h.node k = i := Subtype.ext hk
        rw [he,← hh]
        simp [hinj.eq_iff]
      have hn (k) : h.node k ≠ i := fun hh =>
        he ((h.mark_mem _).mpr ⟨k,congrArg Subtype.val hh⟩)
      have ht := h.inside i.val.property
      simp only [hn,ite_false,sum_const_zero]
      omega
    rw [eq,add_comm,h.degree _ i.property]
  · intro A i hi
    rw [h.price]
    apply h.piece.low _ (mem_image_of_mem Subtype.val hi) i.property p _ (.inl rfl)
    intro he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact h.away j.property
  intro A hn i j hi hj hij
  rw [h.price]
  apply h.small
  · constructor
    · intro u hu
      obtain ⟨v,_,rfl⟩ := mem_image.mp hu
      exact v.property
    intro hs
    exact hn (eq_univ_of_forall fun v => by simpa using hs v.property)
  exact ⟨_,mem_image_of_mem Subtype.val hi,i.property,_,mem_image_of_mem Subtype.val hj,
    j.property,fun he => hij (Subtype.ext (Subtype.ext he))⟩

theorem strict :
    ∃ m n o, OpenTour (part G S) (h.mark 0) (h.mark 1) m ∧
      OpenTour (part G S) (h.mark 0) (h.mark 2) n ∧
      OpenTour (part G S) (h.mark 1) (h.mark 2) o ∧
      length m + length n + length o ≤ 4 * (Fintype.card ↥S : ℝ) - 6 := by
  have hne := h.mark_inj.ne (by decide : (0 : Fin 3) ≠ 1)
  have hd : (neigh (part G S) (h.mark 0)).card = 2 := by
    have hh := h.degree _ (h.node 0).property
    change (neigh (part G S) (h.mark 0)).card + lost G p x S (h.mark 0).val = 3 at hh
    rw [h.mark_eq] at hh
    omega
  have hc (i : ↥S) (hi : (neigh (part G S) i).card = 3) : Core G p x i.val := by
    have hl := Leaf.neighbours G S i
    have hu : (neigh G i.val).card ≤ 3 := h.piece.subcubic _
    exact .inr (.inr (le_antisymm hu (hi ▸ hl.le.trans (card_le_card inter_subset_left))))
  obtain ⟨E,inst,⟨P⟩⟩ := build_chains h.two (h.piece.subcubic.part _) hne hd
    (K:=fun i : ↥S => Core G p x i.val) (h.node 0).property (h.node 1).property hc
  exact hub_strict (T:=h.node) h.hub P

end Gap.Source.Minimal
