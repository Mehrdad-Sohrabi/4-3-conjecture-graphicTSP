import Gap.SourceMobileNarrow

/-! Two unremovable cubic outlets supply disjoint two-edge shores. -/
noncomputable section
namespace Gap.Adaptive
open Finset Slots Shore
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p q : V} {S T : Finset V}

def CubicFork (G : SimpleGraph V) (p : V) :=
  (neigh G p).card = 3 ∧ ∃ u v, u ≠ v ∧ G.Adj p u ∧ G.Adj p v ∧
    (neigh G u).card = 3 ∧ (neigh G v).card = 3

def Rich (G : SimpleGraph V) (S : Finset V) :=
  d G S = 2 ∧ ∃ i ∈ S, (neigh G i).card = 3

def Removable (G : SimpleGraph V) (p : V) :=
  ∃ x, G.Adj p x ∧ Safe G p x

lemma retain_one (hb : ConnectedOn G univ 2) (hp : p ∈ S) (hs : d G S ≤ 2)
    (hc : (neigh G p).card = 3) {u v : V} (hne : u ≠ v) (hu : G.Adj p u) (hv : G.Adj p v) :
    u ∈ S ∨ v ∈ S := by
  by_contra! hh
  have hd : d G {p} = 3 := by rwa [Shore.singleton]
  have ht := transfer G hp hh.1 hh.2 hne hu hv hd
  by_cases he : (S.erase p).Nonempty
  · obtain ⟨w,hw⟩ := he
    have := hb _ w (mem_univ _) hw p (mem_univ _) (notMem_erase _ _)
    omega
  rw [← insert_erase hp,not_nonempty_iff_eq_empty.mp he,insert_empty_eq,hd] at hs
  omega

lemma pair_rich (hb : ConnectedOn G univ 2) (hp : CubicFork G p) (hn : ¬Removable G p) :
    ∃ S T, Rich G S ∧ Rich G T ∧ Disjoint S T ∧ p ∉ S ∧ p ∉ T ∧
      ∃ u ∈ S, ∃ v ∈ T, u ≠ v ∧ G.Adj p u ∧ G.Adj p v ∧
        (neigh G u).card = 3 ∧ (neigh G v).card = 3 := by
  obtain ⟨hc,u,v,hne,hu,hv,du,dv⟩ := hp
  have hh (x) (hx : G.Adj p x) : ∃ S, p ∉ S ∧ x ∈ S ∧ d G S = 2 := by
    have he : ¬Safe G p x := fun h => hn ⟨_,hx,h⟩
    unfold Safe at he
    push Not at he
    obtain ⟨S,hp,hx,hs⟩ := he
    have := hb S p (mem_univ _) hp x (mem_univ _) hx
    exact ⟨Sᶜ,by simpa,mem_compl.mpr hx,by rw [Shore.flip];omega⟩
  obtain ⟨S,hp,hs,ds⟩ := hh _ hu
  obtain ⟨T,hq,ht,dt⟩ := hh _ hv
  refine ⟨S,T,⟨ds,u,hs,du⟩,⟨dt,v,ht,dv⟩,?_,hp,hq,u,hs,v,ht,hne,hu,hv,du,dv⟩
  refine disjoint_left.mpr ?_
  intro w hw hw'
  have hd := hb (S ∩ T) w (mem_univ _) (mem_inter.mpr ⟨hw,hw'⟩) p (mem_univ _) (by simp [hp])
  have he := submod G S T
  have h := retain_one hb (show p ∈ Sᶜ ∩ Tᶜ by simp [hp,hq]) (by omega) hc hne hu hv
  simp [hs,ht] at h

lemma smaller_rich (hb : ConnectedOn G univ 2) (hs : Rich G S) (hp : q ∈ S) (hn : p ∉ S)
    (hq : CubicFork G q) (hd : ¬Removable G q) :
    ∃ A ⊆ S, Rich G A ∧ q ∉ A := by
  obtain ⟨U,W,hu,hw,hd,h₁,h₂,u,hu',w,hw',hne,heu,hew,hcu,hcw⟩ := pair_rich hb hq hd
  have pick {A B : Finset V} {i : V} (ha : Rich G A) (hb' : Rich G B) (hab : Disjoint A B)
      (ha' : q ∉ A) (hb'' : q ∉ B) (hi : i ∈ A) (hi' : i ∈ S) (hc : (neigh G i).card = 3) :
      ∃ A ⊆ S, Rich G A ∧ q ∉ A := by
    by_cases h : B ⊆ S
    · exact ⟨B,h,hb',hb''⟩
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h
    have hn' := disjoint_right.mp hab hx
    have h₁ := hb (Sᶜ ∩ Aᶜ) x (mem_univ _) (by simp [hx',hn']) q (mem_univ _) (by simp [hp])
    have h₂ := hb (S ∩ A) i (mem_univ _) (mem_inter.mpr ⟨hi',hi⟩) p (mem_univ _) (by simp [hn])
    have h₃ := submod G S A
    rw [hs.1,ha.1] at h₃
    exact ⟨_,inter_subset_left,⟨by omega,i,mem_inter.mpr ⟨hi',hi⟩,hc⟩,by simp [ha']⟩
  rcases retain_one hb hp hs.1.le hq.1 hne heu hew with h|h
  · exact pick hu hw hd h₁ h₂ hu' h hcu
  exact pick hw hu hd.symm h₂ h₁ hw' h hcw

theorem two_rich (hb : ConnectedOn G univ 2) (hp : CubicFork G p) (hq : CubicFork G q)
    (hn : ¬Removable G p) (hd : ¬Removable G q) :
    ∃ S T, Rich G S ∧ Rich G T ∧ Disjoint S T ∧ p ∉ S ∧ p ∉ T ∧ q ∉ S ∧ q ∉ T := by
  obtain ⟨S,T,hs,ht,hd',h₁,h₂,_⟩ := pair_rich hb hp hn
  by_cases hx : q ∈ S
  · obtain ⟨A,ha,h,h'⟩ := smaller_rich hb hs hx h₁ hq hd
    exact ⟨A,T,h,ht,hd'.mono_left ha,fun he => h₁ (ha he),h₂,h',disjoint_left.mp hd' hx⟩
  by_cases hy : q ∈ T
  · obtain ⟨A,ha,h,h'⟩ := smaller_rich hb ht hy h₂ hq hd
    exact ⟨S,A,hs,h,hd'.mono_right ha,h₁,fun he => h₂ (ha he),hx,h'⟩
  exact ⟨S,T,hs,ht,hd',h₁,h₂,hx,hy⟩

end Gap.Adaptive
