import Poly.RedRunWeakCases

/-! # Finding a good two-edge shore away from an ineffective corner -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {H J : SimpleGraph V}
    {p q t : V} {S F : Finset V}

theorem red_removable (hj : J ≤ H) (hb : ConnectedOn J univ 2)
    (hp : (neigh H p).card = 3) (hd : (neigh J p).card = 2) : Removable H p := by
  obtain ⟨u,hu,hu'⟩ := not_subset.mp (show ¬neigh H p ⊆ neigh J p from
    fun h => by have := card_le_card h; omega)
  have hx := mem_neigh.mp hu
  have hl : J ≤ Lines.breakAt H p u := by
    intro i j h
    refine ⟨hj h,?_,?_⟩
    · rintro ⟨rfl,rfl⟩
      exact hu' (mem_neigh.mpr h)
    rintro ⟨rfl,rfl⟩
    exact hu' (mem_neigh.mpr h.symm)
  refine ⟨u,hx,?_⟩
  intro A ha hn
  have he := hb A p (mem_univ _) ha u (mem_univ _) hn
  have hh : d J A ≤ d (Lines.breakAt H p u) A := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases he : J.Adj i j
    · simp [Shore.m,he,hl he]
    simp [Shore.m,he]
  rw [break_eq hx]
  simp [ha,hn]
  omega

def PairNeighbors (H : SimpleGraph V) (F : Finset V) :=
  ∀ i, (neigh H i).card = 3 →
    ∃ j ∈ F, ∃ u ∈ F, j ≠ u ∧ H.Adj i j ∧ H.Adj i u

theorem red_rich_away (hb : ConnectedOn H univ 2) (hf : PairNeighbors H F)
    (ht : ∀ i ∈ F, i ≠ t → (neigh H i).card = 3) (hp : (neigh H p).card = 3)
    (hr : ¬Removable H p) : ∃ S, Rich H S ∧ t ∉ S := by
  obtain ⟨i,hi,j,hj,hne,ha,hb'⟩ := hf _ hp
  obtain ⟨u,hu,h₃⟩ : ∃ u, H.Adj p u ∧ (neigh H u).card = 3 := by
    by_cases he : i = t
    · exact ⟨j,hb',ht j hj (he ▸ hne.symm)⟩
    exact ⟨i,ha,ht i hi he⟩
  have hn : ¬Safe H p u := fun hh => hr ⟨u,hu,hh⟩
  unfold Safe at hn
  push Not at hn
  obtain ⟨A,ha,hu',he⟩ := hn
  have hd := hb A p (mem_univ _) ha u (mem_univ _) hu'
  by_cases hc : t ∈ A
  · exact ⟨Aᶜ,⟨by rw [Shore.flip]; omega,u,mem_compl.mpr hu',h₃⟩,by simp [hc]⟩
  exact ⟨A,⟨by omega,p,ha,hp⟩,hc⟩

theorem red_minimal_away (hs : Source.MinimalShore H S) (hd : Subcubic H)
    (hf : PairNeighbors H F) (ht : ∀ i ∈ F, i ≠ t → (neigh H i).card = 3)
    (hp : (neigh H p).card = 3) (hr : ¬Removable H p) (hn : t ∉ S) : p ∉ S := by
  intro h
  obtain ⟨J,hj,hb,i,_,hi,rfl⟩ := hs.localize (F:=F) (A:=fun i => i = p) hd
    (fun i _ => hf i) (fun i hi hc h₂ => by
      have := ht _ hc (ne_of_mem_of_not_mem hi hn)
      omega) ⟨p,h,rfl⟩
  exact hr (red_removable hj.1 hb hp hi)

end Poly.Layout.Physical
