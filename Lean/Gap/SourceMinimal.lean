import Gap.SourceCubic

/-! Recover the minimum three-cut directly on the physical graph.
The two shores each contain at least two vertices of the kernel. -/
noncomputable section
namespace Gap.Source
open Finset GraphicTSP Adaptive Slots Shore Adaptive.Obstruction Chains
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {p x : V} {S T : Finset V}

def side (G : SimpleGraph V) (p x : V) (S : Finset V) :=
  ∃ i ∈ S, Core G p x i ∧ ∃ j ∈ S, Core G p x j ∧ i ≠ j

def capacity (G : SimpleGraph V) (p x : V) (S : Finset V) :=
  d G S + if (p ∈ S ↔ x ∈ S) then 0 else 1

def shore3 (G : SimpleGraph V) (p x : V) (S : Finset V) :=
  side G p x S ∧ side G p x Sᶜ ∧ capacity G p x S = 3

structure Minimal (G : SimpleGraph V) (p x : V) (S : Finset V) : Prop where
  piece : Piece G p x
  away : p ∉ S
  left : side G p x S
  right : side G p x Sᶜ
  cap : capacity G p x S = 3
  small : ∀ T ⊂ S, side G p x T → 4 ≤ capacity G p x T

omit [DecidableEq V] in
theorem side.mono (h : side G p x S) (hs : S ⊆ T) : side G p x T := by
  obtain ⟨i,hi,ci,j,hj,cj,hn⟩ := h
  exact ⟨i,hs hi,ci,j,hs hj,cj,hn⟩

omit [DecidableEq V] in
theorem side.other (h : side G p x S) (v : V) : ∃ i ∈ S, Core G p x i ∧ i ≠ v := by
  obtain ⟨i,hi,ci,j,hj,cj,hn⟩ := h
  by_cases hv : j = v
  · exact ⟨i,hi,ci,hv ▸ hn⟩
  exact ⟨j,hj,cj,hv⟩

theorem capacity.flip : capacity G p x Sᶜ = capacity G p x S := by
  simp only [capacity,Shore.flip,mem_compl,not_iff_not]

theorem Piece.low (h : Piece G p x) (i : V) (hi : i ∈ S) (ci : Core G p x i)
    (j : V) (hj : j ∉ S) (cj : Core G p x j) : 3 ≤ capacity G p x S := by
  have aux (T : Finset V) (hp : p ∉ T) (hx : x ∉ T)
      (v) (hv : v ∈ T) (cv : Core G p x v) : 3 ≤ d G T := by
    rcases cv with e|e|e
    · exact (hp (e ▸ hv)).elim
    · exact (hx (e ▸ hv)).elim
    exact h.cuts T hp hx v hv e
  unfold capacity
  split
  · next he =>
      rw [add_zero]
      by_cases hp : p ∈ S
      · rw [← Shore.flip]
        exact aux Sᶜ (by simp [hp]) (by simp [he.mp hp]) j (mem_compl.mpr hj) cj
      exact aux S hp (mt he.mpr hp) i hi ci
  have := h.base S i (mem_univ _) hi j (mem_univ _) hj
  omega

theorem Piece.find_minimal (h : Piece G p x) (hs : shore3 G p x S) :
    ∃ T, Minimal G p x T := by
  let F := (univ : Finset (Finset V)).filter fun T => p ∉ T ∧ shore3 G p x T
  have witness : F.Nonempty := by
    by_cases hp : p ∈ S
    · refine ⟨Sᶜ,mem_filter.mpr ⟨mem_univ _,by simp [hp],hs.2.1,by
        rw [compl_compl];exact hs.1,by rw [capacity.flip];exact hs.2.2⟩⟩
    exact ⟨S,mem_filter.mpr ⟨mem_univ _,hp,hs⟩⟩
  obtain ⟨T,hT,hm⟩ := exists_min_image F card witness
  obtain ⟨hp,hl,hr,hc⟩ := (mem_filter.mp hT).2
  refine ⟨T,h,hp,hl,hr,hc,?_⟩
  intro A hA ha
  obtain ⟨i,hi,ci,_⟩ := ha.other p
  have hlow := h.low i hi ci p (fun he => hp (hA.1 he)) (.inl rfl)
  by_contra! hn
  have hmem : A ∈ F := mem_filter.mpr ⟨mem_univ _,fun he => hp (hA.1 he),
    ha,hr.mono (compl_le_compl hA.1),by omega⟩
  exact (card_lt_card hA).not_ge (hm A hmem)

namespace Chains
variable (P : Chains G (Core G p x) E)

theorem lift_side (U : Finset ℕ) (hu : U ⊆ P.closed.graph.verts.toFinset) (hn : 2 ≤ U.card)
    (hs : ∀ i : Node (Core G p x), Pack.key i ∈ U → i.val ∈ S) :
    side G p x S := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hn
  obtain ⟨v,rfl⟩ := P.closed.onto i (List.mem_toFinset.mp (hu hi))
  obtain ⟨w,rfl⟩ := P.closed.onto j (List.mem_toFinset.mp (hu hj))
  exact ⟨v.val,hs v hi,v.property,w.val,hs w hj,w.property,
    fun he => hij (congrArg Pack.key (Subtype.ext he))⟩

theorem lift_shore (h : Piece G p x) (U : Finset ℕ) (hu : ThreeShore P.closed.graph U) :
    shore3 G p x (P.lift U.toList) := by
  obtain ⟨hs,hl,hr,hc⟩ := hu
  have h₁ : side G p x (P.lift U.toList) := P.lift_side U hs hl
    (fun i hi => (P.lift_node _ i).mpr (mem_toList.mpr hi))
  have h₂ : side G p x (P.lift U.toList)ᶜ := P.lift_side _ sdiff_subset hr
    (fun i hi => mem_compl.mpr (fun hh =>
      (mem_sdiff.mp hi).2 (mem_toList.mp ((P.lift_node _ i).mp hh))))
  refine ⟨h₁,h₂,?_⟩
  obtain ⟨i,hi,ci,_⟩ := h₁
  obtain ⟨j,hj,cj,_⟩ := h₂
  refine le_antisymm ?_ (h.low _ hi ci _ (mem_compl.mp hj) cj)
  have ht : d G (P.lift U.toList) ≤ ((boundary P.closed.graph U).erase P.edge).card :=
    P.transfer _ _ _
  unfold capacity
  by_cases he : P.edge ∈ boundary P.closed.graph U
  · have := (P.dummy_cross U).mp he
    have := card_erase_add_one he
    split <;> omega
  rw [erase_eq_of_notMem he] at ht
  have := mt (P.dummy_cross U).mpr he
  rw [ite_eq_left (by tauto),add_zero]
  exact ht.trans hc.le

end Chains

theorem Piece.reduce (h : Piece G p x) (hnc : ∃ i, (neigh G i).card = 3) :
    Strict G p x ∨ ∃ S, Minimal G p x S := by
  obtain ⟨E,inst,⟨P⟩⟩ := h.chains
  by_cases hn : ∀ U, ¬ ThreeShore P.closed.graph U
  · exact .inl (P.primitive h hnc hn)
  push Not at hn
  obtain ⟨U,hu⟩ := hn
  exact .inr (h.find_minimal (P.lift_shore h _ hu))

end Gap.Source
