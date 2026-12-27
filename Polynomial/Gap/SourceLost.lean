import Gap.SourceMinimal

/-! A minimum nontrivial three-cut is a matching. All endpoints on
the minimum side are core vertices and the number of lost incidences
there is three, including a possible omitted dummy incidence. -/
noncomputable section
namespace Gap.Source
open Finset Slots Shore
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p x i j : V} {S T : Finset V}

def outside (G : SimpleGraph V) (S : Finset V) (i : V) := neigh G i ∩ Sᶜ
def lost (G : SimpleGraph V) (p x : V) (S : Finset V) (i : V) :=
  (outside G S i).card + if i = p ∧ x ∉ S ∨ i = x ∧ p ∉ S then 1 else 0

theorem outside_count (G : SimpleGraph V) (S : Finset V) (i : V) :
    (outside G S i).card = ∑ j ∈ Sᶜ, m G i j := by
  have eq : outside G S i = Sᶜ.filter (G.Adj i) := by ext; simp [outside,and_comm]
  rw [eq,card_filter]
  rfl

theorem move_cap (hn : p ≠ x) (hi : i ∈ S) :
    capacity G p x S + (neigh G i).card + (if i = p ∨ i = x then 1 else 0) =
      capacity G p x (S.erase i) + 2 * lost G p x S i := by
  have hd : Disjoint {i} Sᶜ := disjoint_singleton_left.mpr (by simpa)
  have hp := partition G hd
  have hc : {i} ∪ Sᶜ = (S.erase i)ᶜ := by ext; simp
  rw [hc,Shore.flip,Shore.flip,Shore.singleton,flow,sum_singleton,← outside_count] at hp
  unfold capacity lost
  simp only [mem_erase]
  split_ifs <;> grind

theorem Piece.lost_bound (h : Piece G p x) (hl : side G p x S) (hr : side G p x Sᶜ)
    (hc : capacity G p x S = 3) (hi : i ∈ S) : lost G p x S i ≤ 1 := by
  obtain ⟨u,hu,cu,hn⟩ := hl.other i
  obtain ⟨v,hv,cv,_⟩ := hr.other i
  have hlow := h.low u (mem_erase.mpr ⟨hn,hu⟩) cu v
    (fun h' => mem_compl.mp hv (mem_erase.mp h').2) cv
  have hdeg : (neigh G i).card ≤ 3 := h.subcubic i
  have := move_cap (G:=G) (p:=p) (x:=x) h.distinct hi
  split at this
  · next he =>
      rcases he with rfl|rfl
      · have := h.left;omega
      · have := h.right;omega
  omega

namespace Minimal
variable (h : Minimal G p x S)
include h

theorem inside (hi : i ∈ S) : lost G p x S i ≤ 1 :=
  h.piece.lost_bound h.left h.right h.cap hi

theorem out (hi : i ∉ S) : lost G p x Sᶜ i ≤ 1 :=
  h.piece.lost_bound h.right (by rw [compl_compl]; exact h.left)
    (capacity.flip.trans h.cap) (mem_compl.mpr hi)

theorem unique (hi : i ∉ S) (hj : j ∈ S) {k : V} (hk : k ∈ S)
    (hj' : G.Adj i j) (hk' : G.Adj i k) : j = k := by
  have hn := h.out hi
  simp only [lost,outside,compl_compl] at hn
  exact card_le_one.mp (by omega : (neigh G i ∩ S).card ≤ 1) _ (mem_inter.mpr
    ⟨mem_neigh.mpr hj',hj⟩) _ (mem_inter.mpr ⟨mem_neigh.mpr hk',hk⟩)

theorem core (hi : i ∈ S) (he : 0 < lost G p x S i) : Core G p x i := by
  by_contra hn
  have hl : side G p x (S.erase i) := by
    obtain ⟨u,hu,cu,v,hv,cv,hne⟩ := h.left
    exact ⟨u,mem_erase.mpr ⟨fun e => hn (e ▸ cu),hu⟩,cu,v,
      mem_erase.mpr ⟨fun e => hn (e ▸ cv),hv⟩,cv,hne⟩
  have hc := h.small (S.erase i) (erase_ssubset hi) hl
  have hd : (neigh G i).card ≤ 3 := h.piece.subcubic i
  have hm := move_cap (G:=G) (p:=p) (x:=x) h.piece.distinct hi
  rw [h.cap,ite_eq_right (show ¬ (i = p ∨ i = x) from by unfold Core at hn; tauto)] at hm
  have : (neigh G i).card ≠ 3 := fun hh => hn (.inr (.inr hh))
  omega

theorem total : (∑ i ∈ S, lost G p x S i) = 3 := by
  have hp := h.away
  have eq (i) (hi : i ∈ S) :
      lost G p x S i = (∑ j ∈ Sᶜ, m G i j) + if x = i then 1 else 0 := by
    simp [lost,outside_count,hp,ne_of_mem_of_not_mem hi hp,eq_comm]
  rw [sum_congr rfl eq,sum_add_distrib]
  have hh := h.cap
  unfold capacity d cut at hh
  by_cases hx : x ∈ S <;> simp [hp,hx] at hh ⊢ <;> exact hh

end Minimal
end Gap.Source
