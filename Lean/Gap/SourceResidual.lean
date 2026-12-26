import Gap.SourceDisconnected

/-!
# Structure of a remaining one-sided branch

The terminal with two attachments is cubic and has a direct cubic
corner neighbor on the branch. The number of cubic vertices there
is odd. If it is one, the direct neighbor must be the bridge end.
-/
noncomputable section
namespace Gap.Source
open Finset Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p c a x y r : V} {C Y : Finset V}
    {L : Exterior X V D} {d e : D} {eff : V → Prop}

namespace Branch

theorem odd (hb : Branch G p a c x Y) (h : Components G p a C eff) :
    Odd (Y.filter fun i => (neigh G i).card = 3).card := by
  have point (i) (hi : i ∈ Y) :
      (neigh G i ∩ Y).card + ∑ j ∈ Yᶜ, m G i j =
        2 + (if (neigh G i).card = 3 then 1 else 0) := by
    have hl := h.base {i} i (mem_univ _) (mem_singleton_self _) p (mem_univ _)
      (by simp [(hb.inside _ hi).1.symm])
    rw [Shore.singleton] at hl
    have hu : (neigh G i).card ≤ 3 := h.cubic i
    have eq : ∑ j ∈ Yᶜ, m G i j = (neigh G i \ Y).card := by
      have eq : neigh G i \ Y = Yᶜ.filter (G.Adj i) := by ext; simp [mem_neigh,and_comm]
      rw [eq,card_filter]
      rfl
    rw [eq,card_inter_add_card_sdiff]
    split <;> omega
  have he := sum_congr (s₁ := Y) rfl point
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at he
  have hcut : ∑ i ∈ Y, ∑ j ∈ Yᶜ, m G i j = 3 := hb.boundary
  obtain ⟨n,hn⟩ := internal_even G Y
  rw [hn,hcut] at he
  rw [Nat.odd_iff,card_filter]
  omega

theorem terminal (hb : Branch G p a c x Y) (h : Components G p a C eff)
    (hr : r = p ∨ r = a) (hn : (neigh G r ∩ Y).card = 2)
    (hi : ∀ i ∈ Y, ¬ eff i) :
    (neigh G r).card = 3 ∧ (neigh G r \ Y).card = 1 ∧
    ∃ j ∈ Y, j ∈ C ∧ G.Adj r j ∧ (neigh G j).card = 3 := by
  have hry : r ∉ Y := by
    intro h'
    have := hb.inside _ h'
    unfold Inner at this
    tauto
  have hcr : c ≠ r := by
    have := hb.start
    unfold Inner at this
    grind
  have hh := h.base (Y ∪ {r}) r (mem_univ _) (by simp) c (mem_univ _)
    (by simp [hb.incoming,hcr])
  have hp := Shore.partition G (show Disjoint Y {r} by simpa)
  have he : flow G Y {r} = 2 := by
    have eq : neigh G r ∩ Y = Y.filter (G.Adj r) := by ext; simp [mem_neigh,and_comm]
    rw [swap,flow,sum_singleton,← hn,eq,card_filter]
    rfl
  rw [he,hb.boundary,Shore.singleton] at hp
  have hu : (neigh G r).card ≤ 3 := h.cubic r
  have h₃ : (neigh G r).card = 3 := by omega
  have hl := card_inter_add_card_sdiff (neigh G r) Y
  have ho : (neigh G r \ Y).card = 1 := by omega
  refine ⟨h₃,ho,?_⟩
  obtain ⟨j,hj,k,hk,hjk,hrj,hrk⟩ := h.pair _ h₃
  have hex : ∃ j ∈ Y, j ∈ C ∧ G.Adj r j := by
    by_cases hjy : j ∈ Y
    · exact ⟨j,hjy,hj,hrj⟩
    by_cases hky : k ∈ Y
    · exact ⟨k,hky,hk,hrk⟩
    exact (hjk (card_le_one.mp ho.le _ (mem_sdiff.mpr ⟨mem_neigh.mpr hrj,hjy⟩)
      _ (mem_sdiff.mpr ⟨mem_neigh.mpr hrk,hky⟩))).elim
  obtain ⟨j,hjy,hj,he⟩ := hex
  have hl := h.base {j} j (mem_univ _) (mem_singleton_self _) p (mem_univ _)
    (by simp [(hb.inside _ hjy).1.symm])
  rw [Shore.singleton] at hl
  have hu : (neigh G j).card ≤ 3 := h.cubic j
  have ht : (neigh G j).card ≠ 2 := fun h₂ => hi j hjy (h.active _ hj h₂)
  exact ⟨j,hjy,hj,he,by omega⟩

end Branch

/-- The residual alternative is phrased only in terms of the original
graph, its set of corners and its effective sites. -/
structure Residual (G : SimpleGraph V) (p a c x r : V) (Y C : Finset V) (eff : V → Prop) :
    Prop where
  connected : Interior G p a
  distant : ¬ G.Adj p a
  source : (neigh G c).card = 3
  corner : x ∈ C
  branch : Branch G p a c x Y
  inactive : ∀ i ∈ Y, ¬ eff i
  terminal : r = p ∨ r = a
  cubic : (neigh G r).card = 3
  contacts : (neigh G r ∩ Y).card = 2
  remaining : (neigh G r \ Y).card = 1
  direct : ∃ j ∈ Y, j ∈ C ∧ G.Adj r j ∧ (neigh G j).card = 3
  odd : Odd (Y.filter fun i => (neigh G i).card = 3).card

theorem Components.residual (h : Components G p a C L.Effective)
    (hl : L.Linked p a) (ha : Exit L a d) (hp : Exit L p e)
    (hc : Inner p a c) (he : L.Effective c) (hn : ¬ Realizable G L p a d e) :
    ∃ x r Y, Residual G p a c x r Y C L.Effective := by
  obtain ⟨h₁,h₂,h₃,x,hx,Y,hb,hi,ht⟩ := h.obstruction hl ha hp hc he hn
  have aux (r : V) (hr : r = p ∨ r = a) (ht : (neigh G r ∩ Y).card = 2) :
      Residual G p a c x r Y C L.Effective := by
    obtain ⟨hd,ho,he⟩ := hb.terminal h hr ht hi
    exact ⟨h₁,h₃,h₂,hx,hb,hi,hr,hd,ht,ho,he,hb.odd h⟩
  rcases ht with ⟨ht,_⟩|⟨_,ht⟩
  · exact ⟨x,p,Y,aux p (.inl rfl) ht⟩
  exact ⟨x,a,Y,aux a (.inr rfl) ht⟩

theorem Residual.cases (h : Residual G p a c x r Y C eff) :
    (G.Adj r x ∧ ∀ j ∈ Y, (neigh G j).card = 3 → j = x) ∨
    3 ≤ (Y.filter fun i => (neigh G i).card = 3).card := by
  have ho := h.odd
  rw [Nat.odd_iff] at ho
  by_cases ht : 3 ≤ (Y.filter fun i => (neigh G i).card = 3).card
  · exact .inr ht
  have only (j) (hj : j ∈ Y) (hd : (neigh G j).card = 3) : j = x :=
    card_le_one.mp (show (Y.filter fun i => (neigh G i).card = 3).card ≤ 1 by omega)
      _ (mem_filter.mpr ⟨hj,hd⟩) _ (mem_filter.mpr ⟨h.branch.outgoing,h.branch.cubic⟩)
  obtain ⟨j,hj,_,he,hd⟩ := h.direct
  exact .inl ⟨only j hj hd ▸ he,only⟩

theorem Components.no_residual (h : Components G p a C L.Effective)
    (hl : L.Linked p a) (ha : Exit L a d) (hp : Exit L p e)
    (hc : Inner p a c) (he : L.Effective c)
    (hs : ∀ x r Y, ¬ Residual G p a c x r Y C L.Effective) : Realizable G L p a d e := by
  by_contra hn
  obtain ⟨x,r,Y,hr⟩ := h.residual hl ha hp hc he hn
  exact hs x r Y hr

end Gap.Source
