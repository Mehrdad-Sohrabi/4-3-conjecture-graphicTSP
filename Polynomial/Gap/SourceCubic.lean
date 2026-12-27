import Gap.SourceWireCut
import Gap.AdaptiveCut

/-! Every resulting completed graph is a 3-edge-connected cubic graph.
A cut separating the two terminals gains one crossing from the dummy.
For all other cuts the three required crossings are physical. -/
noncomputable section
namespace Gap.Source.Chains
open Finset GraphicTSP Adaptive Slots Shore Adaptive.Obstruction
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {p x : V}
variable (P : Chains G (Core G p x) E)

abbrev closed := P.frame (start G p x) (stop G p x)
abbrev edge := P.dummy (start G p x) (stop G p x)

theorem dummy_cross (U : Finset ℕ) :
    P.edge ∈ boundary P.closed.graph U ↔ (p ∈ P.lift U.toList ↔ x ∉ P.lift U.toList) := by
  rw [Cubic3.cross_mem,P.closing]
  have hs : p ∈ P.lift U.toList ↔ Pack.key (start G p x) ∈ U := by
    simpa using! P.lift_node U.toList (start G p x)
  have ht : x ∈ P.lift U.toList ↔ Pack.key (stop G p x) ∈ U := by
    simpa using! P.lift_node U.toList (stop G p x)
  rw [hs,ht]

theorem connected (h : Piece G p x) : Cubic3 P.closed.graph := by
  refine ⟨P.wf _ _ (fun he => h.distinct (congrArg Subtype.val he)),P.cubic h,?_⟩
  rintro U hu ⟨i,hi⟩ ⟨j,hj,hj'⟩
  obtain ⟨v,rfl⟩ := P.closed.onto i (List.mem_toFinset.mp (hu hi))
  obtain ⟨w,rfl⟩ := P.closed.onto j hj
  let S := P.lift U.toList
  have hv : v.val ∈ S := (P.lift_node _ v).mpr (mem_toList.mpr hi)
  have hw : w.val ∉ S := fun hm => hj' (mem_toList.mp ((P.lift_node _ w).mp hm))
  have hl : d G S ≤ ((boundary P.closed.graph U).erase P.edge).card :=
    P.transfer _ _ U.toList
  by_cases he : P.edge ∈ boundary P.closed.graph U
  · have hb := h.base S _ (mem_univ _) hv _ (mem_univ _) hw
    have := card_erase_add_one he
    omega
  have hcut (T : Finset V) (hp : p ∉ T) (hx : x ∉ T)
      (u : Node (Core G p x)) (hu : u.val ∈ T) : 3 ≤ d G T := by
    rcases u.property with hh|hh|hh
    · exact (hp (hh ▸ hu)).elim
    · exact (hx (hh ▸ hu)).elim
    exact h.cuts T hp hx u.val hu hh
  have hm : ¬ (p ∈ S ↔ x ∉ S) := mt (P.dummy_cross _).mpr he
  rw [erase_eq_of_notMem he] at hl
  apply le_trans _ hl
  by_cases hp : p ∈ S
  · rw [← Shore.flip]
    exact hcut Sᶜ (by simp [hp]) (by simp;tauto) w (mem_compl.mpr hw)
  exact hcut S hp (by tauto) v hv

theorem size (h : Piece G p x) (hnc : ∃ i, (neigh G i).card = 3) : 3 ≤ P.closed.graph.verts.toFinset.card := by
  obtain ⟨i,hi⟩ := hnc
  have hip : i ≠ p := by rintro rfl; have := h.left; omega
  have hix : i ≠ x := by rintro rfl; have := h.right; omega
  let u := (⟨i,.inr (.inr hi)⟩ : Node (Core G p x))
  let T := ({u,start G p x,stop G p x} : Finset (Node (Core G p x)))
  have hh : T.card = 3 := by
    have hp : u ≠ start G p x := fun e => hip (congrArg Subtype.val e)
    have hx : u ≠ stop G p x := fun e => hix (congrArg Subtype.val e)
    have hpx : start G p x ≠ stop G p x := fun e => h.distinct (congrArg Subtype.val e)
    simp [T,hp,hx,hpx]
  rw [← hh]
  exact card_le_card_of_injOn Pack.key (fun v _ =>
    List.mem_toFinset.mpr (P.closed.mem v)) Pack.inj.injOn

theorem primitive (h : Piece G p x) (hnc : ∃ i, (neigh G i).card = 3) (hn : ∀ U, ¬ ThreeShore P.closed.graph U) :
    Strict G p x := by
  let H := P.connected h
  exact (P.network (start G p x) (stop G p x)).two_terminal
    (H.primitive hn) (H.simple (P.size h hnc)) H.three (.inl (P.closing _ _))
    (index_node (start G p x)) (index_node (stop G p x))

end Gap.Source.Chains
