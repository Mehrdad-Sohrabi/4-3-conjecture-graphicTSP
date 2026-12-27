import Gap.AdaptiveTwoCut
import Gap.SourceCubic

/-!
# An unsuppressed cut criterion for a two-terminal saving

A physical set of three vertices suffices when each cut separating
them either separates the terminals or has at least three labels.
The construction of the suppressed graph is internal to the proof.
-/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP Obstruction Peripheral Flexible Policy Labelled Terminal Source Source.Chains Slots Shore
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
    {p x : V} {A : Finset V}

def Protected (G : SimpleGraph V) (p x : V) (A : Finset V) :=
  ∀ S : Finset V, ¬ (p ∈ S ↔ x ∉ S) → ∀ i ∈ A, ∀ j ∈ A, i ∈ S → j ∉ S → 3 ≤ d G S

namespace Protected

lemma node (h : Protected G p x A) (hs : 3 ≤ A.card) (hd : Subcubic G)
    {i : V} (hi : i ∈ A) : Core G p x i := by
  by_cases hp : i = p
  · exact Or.inl hp
  by_cases hx : i = x
  · exact Or.inr (Or.inl hx)
  have hm : (A.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi];omega)
  obtain ⟨j,hj⟩ := hm
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  have hcut := h {i} (by simp [Ne.symm hp,Ne.symm hx]) _ hi _ hj' (mem_singleton_self _)
    (mt mem_singleton.mp hne)
  rw [Shore.singleton] at hcut
  exact Or.inr (Or.inr (le_antisymm (hd i) hcut))

variable (P : Chains G (Core G p x) E)

lemma regular (hne : p ≠ x) (h₁ : (neigh G p).card = 2) (h₂ : (neigh G x).card = 2) :
    Regular P.closed.graph := by
  refine ⟨P.wf _ _ (fun he => hne (congrArg Subtype.val he)),?_⟩
  intro v hv
  obtain ⟨i,rfl⟩ := Pack.onto _ _ hv
  rw [P.degree]
  split
  · next hh =>
      rcases hh with rfl|rfl
      · exact congrArg (· + 1) h₁
      exact congrArg (· + 1) h₂
  next hh =>
    rw [add_zero]
    rcases i.property with h|h|h
    · exact (hh (.inl (Subtype.ext h.symm))).elim
    · exact (hh (.inr (Subtype.ext h.symm))).elim
    exact h

lemma valid (h : Regular P.closed.graph) (hc : ConnectedOn G univ 2) : Valid P.edge := by
  refine ⟨h,?_⟩
  rintro U ⟨hu,⟨i,hi⟩,j,hj,hj'⟩
  obtain ⟨v,rfl⟩ := P.closed.onto i (List.mem_toFinset.mp (hu hi))
  obtain ⟨w,rfl⟩ := P.closed.onto j hj
  let S := P.lift U.toList
  have hv : v.val ∈ S := (P.lift_node _ v).mpr (mem_toList.mpr hi)
  have hw : w.val ∉ S := fun hm => hj' (mem_toList.mp ((P.lift_node _ w).mp hm))
  exact (hc S _ (mem_univ _) hv _ (mem_univ _) hw).trans (P.transfer _ _ U.toList)

lemma core (h : Protected G p x A) (hs : 3 ≤ A.card) (hd : Subcubic G)
    (hc : ConnectedOn G univ 2) : Strong P.closed.graph := by
  let f : ↥A → Node (Core G p x) := fun v => ⟨v.val,h.node hs hd v.property⟩
  let K := A.attach.image (Pack.key ∘ f)
  have inj : Function.Injective (Pack.key ∘ f) := fun u v he =>
    Subtype.ext (congrArg (fun w : Node (Core G p x) => w.val) (show f u = f v from Pack.inj he))
  refine ⟨K,?_,?_,?_⟩
  · intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact List.mem_toFinset.mpr (P.closed.mem (f v))
  · rw [show K = A.attach.image (Pack.key ∘ f) from rfl,card_image_of_injective _ inj,card_attach]
    exact hs
  intro U i hi j hj hi' hj'
  obtain ⟨v,_,rfl⟩ := mem_image.mp hi
  obtain ⟨w,_,rfl⟩ := mem_image.mp hj
  let S := P.lift U.toList
  have hv : v.val ∈ S := (P.lift_node _ (f v)).mpr (mem_toList.mpr hi')
  have hw : w.val ∉ S := fun hm => hj' (mem_toList.mp ((P.lift_node _ (f w)).mp hm))
  have hl : d G S ≤ ((boundary P.closed.graph U).erase P.edge).card :=
    P.transfer _ _ U.toList
  by_cases he : P.edge ∈ boundary P.closed.graph U
  · have hb := hc S _ (mem_univ _) hv _ (mem_univ _) hw
    have := card_erase_add_one he
    omega
  rw [erase_eq_of_notMem he] at hl
  exact (h S (mt (P.dummy_cross _).mpr he) _ v.property _ w.property hv hw).trans hl

end Protected

theorem protected_two_terminal (hc : ConnectedOn G univ 2) (hd : Subcubic G) (hne : p ≠ x)
    (h₁ : (neigh G p).card = 2) (h₂ : (neigh G x).card = 2)
    (hs : 3 ≤ A.card) (h : Protected G p x A) :
    ∃ a o, Tour G a ∧ OpenTour G p x o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨E,inst,⟨P⟩⟩ := build_chains (K:=Core G p x) hc hd hne h₁ (.inl rfl)
    (.inr (.inl rfl)) (fun _ he => Or.inr (Or.inr he))
  have hg := Protected.regular P hne h₁ h₂
  have hv := Protected.valid P hg hc
  exact (P.network (start G p x) (stop G p x)).two_terminal_robust hv
    (.inl (P.closing _ _)) (index_node (start G p x)) (index_node (stop G p x))
    (Protected.core P h hs hd hc)

end Gap.Adaptive
