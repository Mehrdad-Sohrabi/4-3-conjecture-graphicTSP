import Gap.AdaptivePhysicalHub
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # The physical two-site problem with a red ring cover -/
noncomputable section
namespace Gap.Adaptive
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V}
    {p a x y i j : V} {S T C : Finset V}

def orbit (F : SimpleGraph V) (i : V) := univ.filter (F.Reachable i)

@[simp] lemma orbit_mem : j ∈ orbit F i ↔ F.Reachable i j := by simp [orbit]

structure Marked (G : SimpleGraph V) (p a : V) (C : Finset V) (F : SimpleGraph V) : Prop where
  base : ConnectedOn G univ 2
  sub : Subcubic G
  distinct : p ≠ a
  noncycle : ∃ i, (neigh G i).card = 3
  cubic : ∀ i, (neigh G i).card = 3 → i ∈ C
  corners : ∀ i ∈ C, i ≠ p → i ≠ a → (neigh G i).card = 3
  triangles : Triangles G C
  away : ∀ S, p ∉ S → a ∉ S → ∀ i ∈ S, (neigh G i).card = 3 → d G S ≠ 2
  host : F ≤ G
  red : ∀ i j, F.Adj i j → i ∈ C
  two : ∀ i ∈ C, (neigh F i).card = 2
  odd : ∀ i ∈ C, Odd (orbit F i).card

namespace Marked
variable (h : Marked G p a C F)
include h

lemma rev : Marked G a p C F :=
  ⟨h.base,h.sub,h.distinct.symm,h.noncycle,h.cubic,
    fun _ hi ha hp => h.corners _ hi hp ha,h.triangles,fun _ ha hp => h.away _ hp ha,
    h.host,h.red,h.two,h.odd⟩

lemma min (i : V) : 2 ≤ (neigh G i).card := by
  obtain ⟨j,hj⟩ : ∃ j, j ≠ i := by
    by_cases h' : p = i
    · exact ⟨a,h' ▸ h.distinct.symm⟩
    exact ⟨p,h'⟩
  rw [← Shore.singleton]
  exact h.base _ _ (mem_univ _) (mem_singleton_self i) _ (mem_univ _) (mt mem_singleton.mp hj)

lemma alternatives (i : V) : (neigh G i).card = 2 ∨ (neigh G i).card = 3 := by
  have := h.min i
  have hh : (neigh G i).card ≤ 3 := h.sub i
  omega

lemma third (S : Finset V) (hp : p ∉ S) (ha : a ∉ S) (i) (hi : i ∈ S)
    (hc : (neigh G i).card = 3) : 3 ≤ d G S :=
  Nat.lt_of_le_of_ne (h.base S _ (mem_univ _) hi _ (mem_univ _) hp)
    (Ne.symm (h.away S hp ha i hi hc))

lemma conditions : Conditions G (insert p (insert a C)) p a := by
  refine ⟨by simp,by simp,h.base,?_⟩
  intro S hp ha i hi hiS
  have hn := ne_of_mem_of_not_mem hiS hp
  have hn' := ne_of_mem_of_not_mem hiS ha
  exact h.third S hp ha i hiS (h.corners _ (by simpa [hn,hn'] using hi) hn hn')

lemma two_neighbours (hi : i ∈ C) : ∃ u v, u ≠ v ∧ F.Adj i u ∧ F.Adj i v := by
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp
    (show 1 < (neigh F i).card by rw [h.two _ hi];decide)
  exact ⟨u,v,hne,mem_neigh.mp hu,mem_neigh.mp hv⟩

lemma fork (hh : (neigh G i).card = 3) :
    ∃ u v, Shore.Fork G (insert p (insert a C)) i u v ∧ F.Adj i u ∧ F.Adj i v := by
  obtain ⟨u,v,huv,hu,hv⟩ := h.two_neighbours (h.cubic _ hh)
  exact ⟨u,v,⟨by rw [Shore.singleton,hh],h.host hu,h.host hv,huv,
    by simp [h.red _ _ hu.symm],by simp [h.red _ _ hv.symm]⟩,hu,hv⟩

lemma part (hi : i ∈ C) : orbit F i ⊆ C := by
  intro j hj
  rw [orbit_mem,SimpleGraph.reachable_iff_reflTransGen] at hj
  cases hj with
  | refl => exact hi
  | tail _ he => exact h.red _ _ he.symm

lemma even (hc : ∀ i ∈ C, (neigh G i).card = 3) : Even C.card := by
  have eq : C = univ.filter (fun i => Odd (G.degree i)) := by
    ext i
    have same : G.degree i = (neigh G i).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext j
      simp
    simp only [mem_filter,mem_univ,true_and,same]
    rcases h.alternatives i with he|he
    · exact iff_of_false (fun hi => by have := hc _ hi;omega) (by rw [he];decide)
    exact iff_of_true (h.cubic _ he) (by rw [he];decide)
  rw [eq]
  exact G.even_card_odd_degree_vertices

lemma other (hc : ∀ i ∈ C, (neigh G i).card = 3) (hi : i ∈ C) :
    ∃ j ∈ C, ¬F.Reachable i j := by
  by_contra! hn
  have eq : orbit F i = C := Subset.antisymm (h.part hi) (fun _ hj => orbit_mem.mpr (hn _ hj))
  have hh := h.odd _ hi
  rw [eq] at hh
  exact Nat.not_odd_iff_even.mpr (h.even hc) hh

lemma cycle (hi : i ∈ C) :
    ∃ (r : ℕ → V) (n : ℕ), Odd n ∧ r n = r 0 ∧
      ∀ j < n, F.Reachable i (r j) ∧ F.Adj (r j) (r (j+1)) := by
  have hcyc : F.IsCycles := by
    intro u hu
    have hm : u ∈ C := by
      obtain ⟨v,hv⟩ := hu
      exact h.red _ _ hv
    have he : F.neighborSet u = ↑(neigh F u) := by ext j;simp
    rw [he,Set.ncard_coe_finset,h.two _ hm]
  let c := F.connectedComponentMk i
  have hv (u) : u ∈ c.supp ↔ F.Reachable i u :=
    (c.mem_supp_iff u).trans ⟨fun he => (SimpleGraph.ConnectedComponent.exact he).symm,
      fun he => SimpleGraph.ConnectedComponent.sound he.symm⟩
  obtain ⟨w,_,_,hw,_⟩ := h.two_neighbours hi
  obtain ⟨P,hP,hS⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    ((hv i).mpr .rfl) (show F.neighborSet i |>.Nonempty from ⟨w,hw⟩)
  have hp (j) : F.Reachable i (P.getVert j) :=
    (hv _).mp (by rw [← hS];exact P.mem_verts_toSubgraph.mpr (P.getVert_mem_support j))
  have eq : (orbit F i).card = P.length := by
    rw [← Fintype.card_fin P.length,← card_univ]
    symm
    apply card_bij (fun j _ => P.getVert j.val)
    · intro j _;exact orbit_mem.mpr (hp _)
    · exact fun a _ b _ he => Fin.ext (hP.getVert_injOn' a.isLt b.isLt he)
    intro u hu
    have hm : u ∈ P.support := P.mem_verts_toSubgraph.mp
      (by rw [hS];exact (hv _).mpr (orbit_mem.mp hu))
    obtain ⟨n,hn,hne⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm
    rcases hne.eq_or_lt with rfl|hlt
    · have := (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hP).2
      exact ⟨⟨0,by omega⟩,mem_univ _,by simpa using hn⟩
    exact ⟨⟨n,hlt⟩,mem_univ _,hn⟩
  exact ⟨P.getVert,P.length,eq ▸ h.odd _ hi,by simp,
    fun j hj => ⟨hp j,P.adj_getVert_succ hj⟩⟩

end Marked
end Gap.Adaptive
