import Gap.SourceSlicePlan

/-! A path through each surviving component witnesses a separate
crossing of every cut between the outgoing sites. -/
noncomputable section
namespace Gap.Source

open Finset Slots Lines Shore
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {p c a x y : V} {C U Y S : Finset V}

namespace Slice

omit [Fintype V] [DecidableEq V] in
theorem rev (h : Slice G p a U) : Slice G a p U :=
  ⟨fun _ hi => ⟨(h.inside _ hi).2,(h.inside _ hi).1⟩,
   fun i hi j hj => h.closed i hi j ⟨hj.2,hj.1⟩,h.connected⟩

theorem attached (h : Slice G p a U) (hg : TwoConnected G) (hne : p ≠ a)
    (hn : U.Nonempty) : (neigh G p ∩ U).Nonempty := by
  have hap : a ∉ U := fun he => (h.inside _ he).2 rfl
  have hpp : p ∉ U := fun he => (h.inside _ he).1 rfl
  obtain ⟨i,hi,j,hj,hja,he⟩ := hg a U hap hn ⟨p,hpp,hne⟩
  have hjp : j = p := by by_contra ha; exact hj (h.closed i hi j ⟨ha,hja⟩ he)
  subst j
  exact ⟨i,mem_inter.mpr ⟨mem_neigh.mpr he.symm,hi⟩⟩

theorem crossing (h : Slice G p a U)
    (hp : (neigh G p ∩ U).Nonempty) (ha : (neigh G a ∩ U).Nonempty)
    (hps : p ∈ S) (has : a ∉ S) :
    ∃ i ∈ S, ∃ j ∉ S, G.Adj i j ∧ (i ∈ U ∨ j ∈ U) ∧
      (i ∈ U ∨ i = p) ∧ (j ∈ U ∨ j = a) := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := ha
  obtain ⟨hpi,hi⟩ := mem_inter.mp hi
  obtain ⟨haj,hj⟩ := mem_inter.mp hj
  by_cases his : i ∈ S
  · by_cases hjs : j ∈ S
    · exact ⟨j,hjs,a,has,(mem_neigh.mp haj).symm,.inl hj,.inl hj,.inr rfl⟩
    by_contra! hn
    have hc := h.connected (fun x => x ∈ S) (fun u hu v hv he =>
      ⟨fun hus => by_contra fun hvs =>
        (hn u hus v hvs he (.inl hu) (.inl hu)).1 hv,
       fun hvs => by_contra fun hus =>
        (hn v hvs u hus he.symm (.inl hv) (.inl hv)).1 hu⟩) i hi j hj
    exact hjs (hc.mp his)
  exact ⟨p,hps,i,his,mem_neigh.mp hpi,.inr hi,.inr rfl,.inl hi⟩

theorem crossing_bound
    {i j u v : V} (hi : i ∈ S) (hj : j ∉ S) (hij : G.Adj i j)
    (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v) (hne : ¬ (u = i ∧ v = j)) :
    2 ≤ d G S := by
  have he : (breakAt G i j).Adj u v := ⟨huv,hne,fun h => hj (h.1 ▸ hu)⟩
  have hp : 0 < d (breakAt G i j) S := by
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨_,hu,sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨_,mem_compl.mpr hv,show 0 < m _ _ _ by simp [m,he]⟩⟩
  rw [break_eq hij S,ite_eq_right (by simp [hi,hj])]
  omega

theorem double (h : Slice G p a U) (h' : Slice G p a Y) (hdis : Disjoint U Y)
    (hp : (neigh G p ∩ U).Nonempty) (ha : (neigh G a ∩ U).Nonempty)
    (hp' : (neigh G p ∩ Y).Nonempty) (ha' : (neigh G a ∩ Y).Nonempty)
    (hps : p ∈ S) (has : a ∉ S) : 2 ≤ d G S := by
  obtain ⟨i,hi,j,hj,hij,_,hi',hj'⟩ := h.crossing hp ha hps has
  obtain ⟨u,hu,v,hv,huv,hmem,_⟩ := h'.crossing hp' ha' hps has
  apply crossing_bound hi hj hij hu hv huv
  rintro ⟨rfl,rfl⟩
  rcases hmem with hmem|hmem
  · exact hi'.elim (fun hm => disjoint_left.mp hdis hm hmem) (h'.inside _ hmem).1
  exact hj'.elim (fun hm => disjoint_left.mp hdis hm hmem) (h'.inside _ hmem).2

theorem restore (h : Slice H p a U) (h' : Slice H p a Y) (hdis : Disjoint U Y)
    (hp : (neigh H p ∩ U).Nonempty) (ha : (neigh H a ∩ U).Nonempty)
    (hp' : (neigh H p ∩ Y).Nonempty) (ha' : (neigh H a ∩ Y).Nonempty)
    (hcuts : ∀ S : Finset V, S.Nonempty → p ∉ S → a ∉ S → 2 ≤ d H S) :
    ConnectedOn H univ 2 := by
  intro S i _ hi j _ hj
  by_cases hps : p ∈ S <;> by_cases has : a ∈ S
  · rw [← Shore.flip]
    exact hcuts _ ⟨j,mem_compl.mpr hj⟩ (by simp [hps]) (by simp [has])
  · exact h.double h' hdis hp ha hp' ha' hps has
  · rw [← Shore.flip]
    exact h.double h' hdis hp ha hp' ha' (mem_compl.mpr hps) (by simp [has])
  exact hcuts _ ⟨i,hi⟩ hps has

/-- After deleting an edge across a studied component, the cuts away
from the exits are still large when both ends were cubic. -/
theorem after_cut (hb : ConnectedOn G univ 2)
    (haway : ∀ S : Finset V, p ∉ S → a ∉ S →
      ∀ i ∈ S, (neigh G i).card = 3 → 3 ≤ d G S)
    (he : G.Adj c x) (h₃ : (neigh G c).card = 3)
    (hx : Inner p a x → (neigh G x).card = 3)
    (S : Finset V) (hs : S.Nonempty) (hp : p ∉ S) (ha : a ∉ S) :
    2 ≤ d (breakAt G c x) S := by
  obtain ⟨i,hi⟩ := hs
  have hl := hb S i (mem_univ _) hi p (mem_univ _) hp
  have ht := break_eq he S
  split at ht
  · omega
  rename_i hn
  by_cases hcs : c ∈ S
  · have := haway S hp ha c hcs h₃
    omega
  have hxs : x ∈ S := by tauto
  have hi : Inner p a x := ⟨ne_of_mem_of_not_mem hxs hp,ne_of_mem_of_not_mem hxs ha⟩
  have := haway S hp ha x hxs (hx hi)
  omega

end Slice
end Gap.Source
