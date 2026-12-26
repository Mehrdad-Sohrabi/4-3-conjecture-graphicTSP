import Gap.AdaptiveHotCuts
import Gap.AdaptiveForks

/-! A thin outlet and a nonremovable cubic outlet. If the interior
is disconnected, the two cubic contacts at the latter outlet supply
two disjoint branching shores away from either outlet. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G H : SimpleGraph V} {p c a x q : V} {C U Y Z S : Finset V}
    {L : Exterior X V D} {d e : D}

open Adaptive

lemma Slice.no_terminal_edge (h : Slice G p q U) (hn : ¬ Interior G p q)
    (hb : ConnectedOn G univ 2) (hd : Subcubic G) (hne : p ≠ q)
    (dp : (neigh G p).card = 2) (hu : U.Nonempty) :
    ¬ G.Adj q p := by
  obtain ⟨Y,hy,hY,hdis⟩ := h.other hn
  obtain ⟨u,hu⟩ := h.attached (Shore.nonseparable hb hd) hne hu
  obtain ⟨v,hv⟩ := hy.attached (Shore.nonseparable hb hd) hne hY
  obtain ⟨hu,hu'⟩ := mem_inter.mp hu
  obtain ⟨hv,hv'⟩ := mem_inter.mp hv
  have huq := (h.inside _ hu').2
  have hvq := (hy.inside _ hv').2
  have huv : u ≠ v := fun he => disjoint_left.mp hdis hu' (he.symm ▸ hv')
  intro he
  have hsub : ({u,v,q} : Finset V) ⊆ neigh G p :=
    insert_subset hu (insert_subset hv (singleton_subset_iff.mpr (mem_neigh.mpr he.symm)))
  have hh := card_le_card hsub
  simp [huv,huq,hvq,dp] at hh

lemma contact_shore (hn : ¬ Interior G p q) (hb : ConnectedOn G univ 2) (hd : Subcubic G)
    (hne : p ≠ q) (dp : (neigh G p).card = 2) (hfixed : ¬ Removable G q)
    (hx : Inner p q x) (h₃ : (neigh G x).card = 3) (he : G.Adj q x) :
    ∃ S, Rich G S ∧ p ∉ S ∧ q ∉ S ∧ x ∈ S := by
  obtain ⟨Y,hy,hxy⟩ := Slice.exists_of_inner G hx
  obtain ⟨U,hu,hU,hdis⟩ := hy.other hn
  have hp : p ∉ Y := fun h => (hy.inside _ h).1 rfl
  have hq : q ∉ Y := fun h => (hy.inside _ h).2 rfl
  obtain ⟨h₁,_,h₁'⟩ := hy.bounds_hot hne hb hd ⟨_,hxy⟩ hu hU hdis
  obtain ⟨h₂,_,_⟩ := hy.rev.bounds_hot hne.symm hb hd ⟨_,hxy⟩ hu.rev hU hdis
  by_cases h : 2 ≤ (neigh G q ∩ Y).card
  · have hs : ¬ (∀ T ⊆ Y, x ∈ T → Shore.d G T ≠ 2) :=
      fun hh => hfixed ⟨x,he,hy.rev.join_safe hu.rev hdis hb hd hne.symm hU hxy he h hh⟩
    push Not at hs
    obtain ⟨T,ht,hx,ht'⟩ := hs
    exact ⟨T,⟨ht',x,hx,h₃⟩,fun h => hp (ht h),fun h => hq (ht h),hx⟩
  have h₁'' : ¬ 2 ≤ (neigh G p ∩ Y).card := fun ht => by have := (h₁' ht).2; omega
  exact ⟨Y,⟨by rw [hy.boundary hne];omega,x,hxy,h₃⟩,hp,hq,hxy⟩

theorem unique_interior {act : V → Prop}
    (hb : ConnectedOn G univ 2) (hd : Subcubic G) (hne : p ≠ q)
    (dp : (neigh G p).card = 2) (dq : (neigh G q).card = 3)
    (hpair : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hactive : ∀ i ∈ C, (neigh G i).card = 2 → act i)
    (hfixed : ¬ Removable G q)
    (hhigh : ∀ i, Inner p q i → act i → (neigh G i).card = 3 ∧ ¬ Removable G i)
    (huniq : ¬ ∃ S T : Finset V, Rich G S ∧ Rich G T ∧ Disjoint S T ∧
      p ∉ S ∧ p ∉ T ∧ q ∉ S ∧ q ∉ T) :
    Interior G p q := by
  by_contra hn
  have hex : ∃ i, Inner p q i := by
    by_contra! hh
    exact hn (fun _ _ i _ hi _ => (hh i hi).elim)
  obtain ⟨i,hi⟩ := hex
  obtain ⟨U,hu,hi'⟩ := Slice.exists_of_inner G hi
  have hqp := hu.no_terminal_edge hn hb hd hne dp ⟨i,hi'⟩
  have hs (x) (hx : x ∈ C) (he : G.Adj q x) : ∃ S, Rich G S ∧ p ∉ S ∧ q ∉ S ∧ x ∈ S := by
    have hxi : Inner p q x := ⟨fun h => hqp (h ▸ he),he.ne.symm⟩
    apply contact_shore hn hb hd hne dp hfixed hxi _ he
    have h₂ := hb {x} x (mem_univ _) (mem_singleton_self _) q (mem_univ _) (by simp [he.ne])
    rw [Shore.singleton] at h₂
    have h₃ : (neigh G x).card ≤ 3 := hd x
    have : (neigh G x).card = 2 → (neigh G x).card = 3 :=
      fun h => (hhigh _ hxi (hactive _ hx h)).1
    omega
  obtain ⟨x,hx,y,hy,hxy,hqx,hqy⟩ := hpair q dq
  obtain ⟨S,hs',hps,hqs,hxs⟩ := hs x hx hqx
  obtain ⟨T,ht',hpt,hqt,hyt⟩ := hs y hy hqy
  refine huniq ⟨S,T,hs',ht',disjoint_left.mpr ?_,hps,hpt,hqs,hqt⟩
  intro w hw hw'
  have hc := hb (S ∩ T) w (mem_univ _) (mem_inter.mpr ⟨hw,hw'⟩) q (mem_univ _) (by simp [hqs])
  have hd := submod G S T
  rw [hs'.1,ht'.1] at hd
  have h := retain_one hb (show q ∈ Sᶜ ∩ Tᶜ by simp [hqs,hqt]) (by omega) dq hxy hqx hqy
  simp [hxs,hyt] at h

end Gap.Source
