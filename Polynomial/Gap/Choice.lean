import Gap.Shore

/-! # Choosing a ring edge at a cubic terminal (Section 9.3)
Here C marks the vertices that survive suppression. No contraction
is needed for the cut arguments.
-/
open Finset
open scoped Classical
namespace Gap.Shore
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {C A B : Finset V} {p a u v : V}

structure Conditions (G : SimpleGraph V) (C : Finset V) (p a : V) : Prop where
  pC : p ∈ C
  aC : a ∈ C
  base : ConnectedOn G univ 2
  away : ∀ A : Finset V, p ∉ A → a ∉ A → ∀ x ∈ C, x ∈ A → 3 ≤ d G A

theorem Conditions.rev (h : Conditions G C p a) : Conditions G C a p :=
  ⟨h.aC,h.pC,h.base,fun A ha hp => h.away A hp ha⟩

structure Fork (G : SimpleGraph V) (C : Finset V) (p u v : V) : Prop where
  deg : d G {p} = 3
  left : G.Adj p u
  right : G.Adj p v
  diff : u ≠ v
  uc : u ∈ C
  vc : v ∈ C

def Safe (G : SimpleGraph V) (p x : V) : Prop :=
  ∀ A : Finset V, p ∈ A → x ∉ A → 3 ≤ d G A

theorem Conditions.separates (h : Conditions G C p a)
    {x : V} (hx : x ∈ C) (hp : p ∈ A) (ho : x ∉ A) (hs : d G A < 3) :
    a ∉ A ∧ d G A = 2 := by
  constructor
  · intro ha
    have hh := h.away Aᶜ (by simpa) (by simpa) x hx (mem_compl.mpr ho)
    rw [flip] at hh
    omega
  have := h.base A p (mem_univ _) hp x (mem_univ _) ho
  omega

theorem one (h : Conditions G C p a) (f : Fork G C p u v) :
    Safe G p u ∨ Safe G p v := by
  by_contra! hbad
  unfold Safe at hbad
  push Not at hbad
  obtain ⟨⟨S,hS,hu,hsl⟩,T,hT,hv,htl⟩ := hbad
  obtain ⟨ha,hs⟩ := h.separates f.uc hS hu hsl
  obtain ⟨hb,ht⟩ := h.separates f.vc hT hv htl
  have hl := h.base (Sᶜ ∩ Tᶜ) a (mem_univ _) (by simp [ha,hb]) p (mem_univ _) (by simp [hS])
  have hsub := submod G S T
  have hle : d G (S ∩ T) ≤ 2 := by omega
  have hp := mem_inter.mpr ⟨hS,hT⟩
  have hlt := transfer G hp (show u ∉ S ∩ T by simp [hu])
    (show v ∉ S ∩ T by simp [hv]) f.diff f.left f.right f.deg
  by_cases hne : ((S ∩ T).erase p).Nonempty
  · obtain ⟨w,hw⟩ := hne
    have := h.base _ w (mem_univ _) hw p (mem_univ _) (notMem_erase _ _)
    omega
  rw [← insert_erase hp,not_nonempty_iff_eq_empty.mp hne,insert_empty_eq,f.deg] at hle
  omega

def Protected (G : SimpleGraph V) (C : Finset V) (p a x : V) : Prop :=
  ∀ A : Finset V, d G A = 3 → p ∈ A → a ∉ A →
    (∃ w ∈ C, w ∈ A ∧ w ≠ p) → x ∈ A

theorem protect (h3 : ConnectedOn G C 3) (hp : p ∈ C) (ha : a ∈ C)
    (f : Fork G C p u v) : Protected G C p a u ∨ Protected G C p a v := by
  by_contra! hbad
  unfold Protected at hbad
  push Not at hbad
  obtain ⟨⟨S,hS,hpS,haS,⟨x,hx,hxS,hxp⟩,hu⟩,T,hT,hpT,haT,⟨y,hy,hyT,hyp⟩,hv⟩ := hbad
  rcases laminar G h3 hS hT hp ha hpS hpT haS haT with h|h
  · have hl := transfer G hpS hu (fun h' => hv (h v f.vc h')) f.diff f.left f.right f.deg
    have := h3 (S.erase p) x hx (mem_erase.mpr ⟨hxp,hxS⟩) p hp (notMem_erase _ _)
    omega
  · have hl := transfer G hpT (fun h' => hu (h u f.uc h')) hv f.diff f.left f.right f.deg
    have := h3 (T.erase p) y hy (mem_erase.mpr ⟨hyp,hyT⟩) p hp (notMem_erase _ _)
    omega

def Apart (G : SimpleGraph V) (p x a y : V) : Prop :=
  ∀ B : Finset V, p ∈ B → x ∉ B → (a ∈ B ↔ y ∉ B) → 4 ≤ d G B

theorem separated (h : Conditions G C p a) (ha : a ∉ A) (hp : p ∈ A) (h2 : d G A = 2)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hs : Safe G p x) (ht : Safe G a y) :
    x ∈ A ∧ y ∉ A ∧ Apart G p x a y := by
  have hxA : x ∈ A := by
    by_contra ho
    have := hs A hp ho
    omega
  have hyA : y ∉ A := by
    intro hyA
    have := ht Aᶜ (mem_compl.mpr ha) (by simpa)
    rw [flip] at this
    omega
  refine ⟨hxA,hyA,?_⟩
  intro B hpB hxB hab
  by_contra! hb
  have h1 := h.base (A ∩ B) p (mem_univ _) (by simp [hp,hpB]) a (mem_univ _) (by simp [ha])
  have h2' := h.away (A ∩ Bᶜ) (by simp [hpB]) (by simp [ha]) x hx (by simp [hxA,hxB])
  apply no_cross G A B (by omega) (h2.le.trans h1) h2'
  by_cases haB : a ∈ B
  · have hyB := hab.mp haB
    have h3 := h.base (Aᶜ ∩ B) a (mem_univ _) (by simp [ha,haB]) p (mem_univ _) (by simp [hp])
    have h4 := h.away (Aᶜ ∩ Bᶜ) (by simp [hp]) (by simp [haB]) y hy (by simp [hyA,hyB])
    omega
  have hyB : y ∈ B := by tauto
  have h3 := h.away (Aᶜ ∩ B) (by simp [hp]) (by simp [haB]) y hy (by simp [hyA,hyB])
  have h4 := h.base (Aᶜ ∩ Bᶜ) a (mem_univ _) (by simp [ha,haB]) p (mem_univ _) (by simp [hp])
  omega

theorem avoid (hpa : p ≠ a) (h3 : ConnectedOn G C 3) (hp : p ∈ C) (ha : a ∈ C)
    {x y z : V} (hx : x ∈ C) (hx' : Protected G C p a x)
    (f : Fork G C a y z) (hyp : y ≠ p) (hzp : z ≠ p) :
    (y ≠ x ∧ Apart G p x a y) ∨ (z ≠ x ∧ Apart G p x a z) := by
  have step (w : V) (hw : w ∈ C) (hwp : w ≠ p)
      (h : ¬ (w ≠ x ∧ Apart G p x a w)) :
      ∃ S : Finset V, p ∈ S ∧ x ∉ S ∧ a ∈ S ∧ w ∉ S ∧ d G S = 3 ∨ w = x := by
    by_cases he : w = x
    · exact ⟨∅,.inr he⟩
    have hb : ¬ Apart G p x a w := fun h' => h ⟨he,h'⟩
    unfold Apart at hb
    push Not at hb
    obtain ⟨S,hpS,hxS,haw,hl⟩ := hb
    have := h3 _ p hp hpS x hx hxS
    have hd : d G S = 3 := by omega
    have haS : a ∈ S := by
      by_contra ho
      exact hxS (hx' S hd hpS ho ⟨w,hw,by tauto,hwp⟩)
    exact ⟨S,.inl ⟨hpS,hxS,haS,haw.mp haS,hd⟩⟩
  have both (S : Finset V) (hpS : p ∈ S) (haS : a ∈ S) (hyS : y ∉ S) (hzS : z ∉ S)
      (hd : d G S = 3) : False := by
    have hl := transfer G haS hyS hzS f.diff f.left f.right f.deg
    have := h3 (S.erase a) p hp (mem_erase.mpr ⟨hpa,hpS⟩) a ha (notMem_erase _ _)
    omega
  refine or_iff_not_imp_left.mpr fun h => ?_
  by_contra h'
  obtain ⟨S,hS⟩ := step y f.uc hyp h
  obtain ⟨T,hT⟩ := step z f.vc hzp h'
  rcases hS with ⟨hpS,hxS,haS,hyS,hdS⟩|hy
  · rcases hT with ⟨hpT,hxT,haT,hzT,hdT⟩|hz
    · rcases laminar G h3 hdS hdT hp hx hpS hpT hxS hxT with g|g
      · exact both S hpS haS hyS (fun e => hzT (g _ f.vc e)) hdS
      exact both T hpT haT (fun e => hyS (g _ f.uc e)) hzT hdT
    exact both S hpS haS hyS (hz.symm ▸ hxS) hdS
  rcases hT with ⟨hpT,hxT,haT,hzT,hdT⟩|hz
  · exact both T hpT haT (hy.symm ▸ hxT) hzT hdT
  exact f.diff (hy.trans hz.symm)

theorem thick (h : Conditions G C p a)
    (h0 : ¬∃ S : Finset V, p ∈ S ∧ a ∉ S ∧ d G S = 2) : ConnectedOn G C 3 := by
  intro A i hi hiA j hj hjA
  by_contra! hs
  by_cases hp : p ∈ A
  · obtain ⟨ha,he⟩ := h.separates hj hp hjA hs
    exact h0 ⟨A,hp,ha,he⟩
  have hp' := mem_compl.mpr hp
  obtain ⟨ha,he⟩ := h.separates hi hp' (by simpa) (by rwa [flip])
  exact h0 ⟨Aᶜ,hp',ha,he⟩

theorem two (hpa : p ≠ a) (h : Conditions G C p a)
    {y z : V} (f : Fork G C p u v) (g : Fork G C a y z)
    (ho : (∃ S : Finset V, p ∈ S ∧ a ∉ S ∧ d G S = 2) ∨ (y ≠ p ∧ z ≠ p)) :
    ∃ x w, (x = u ∨ x = v) ∧ (w = y ∨ w = z) ∧ w ≠ x ∧
      Safe G p x ∧ Safe G a w ∧ Apart G p x a w := by
  by_cases h2 : ∃ S : Finset V, p ∈ S ∧ a ∉ S ∧ d G S = 2
  · obtain ⟨A,hp,ha,hA⟩ := h2
    obtain ⟨x,hx,hxc,hs⟩ : ∃ x, (x = u ∨ x = v) ∧ x ∈ C ∧ Safe G p x :=
      (one h f).elim (fun h => ⟨u,Or.inl rfl,f.uc,h⟩) (fun h => ⟨v,Or.inr rfl,f.vc,h⟩)
    obtain ⟨w,hw,hwc,ht⟩ : ∃ w, (w = y ∨ w = z) ∧ w ∈ C ∧ Safe G a w :=
      (one h.rev g).elim (fun h => ⟨y,Or.inl rfl,g.uc,h⟩) (fun h => ⟨z,Or.inr rfl,g.vc,h⟩)
    obtain ⟨hxA,hwA,hsep⟩ := separated h ha hp hA hxc hwc hs ht
    exact ⟨x,w,hx,hw,(ne_of_mem_of_not_mem hxA hwA).symm,hs,ht,hsep⟩
  have h3 := thick h h2
  obtain ⟨x,hx,hxc,hx'⟩ : ∃ x, (x = u ∨ x = v) ∧ x ∈ C ∧ Protected G C p a x :=
    (protect h3 h.pC h.aC f).elim (fun h => ⟨u,Or.inl rfl,f.uc,h⟩)
      (fun h => ⟨v,Or.inr rfl,f.vc,h⟩)
  have hp : Safe G p x := fun S hh h' => h3 S _ h.pC hh _ hxc h'
  obtain ⟨hy,hz⟩ := ho.resolve_left h2
  rcases avoid hpa h3 h.pC h.aC hxc hx' g hy hz with ⟨hne,ha⟩|⟨hne,ha⟩
  · exact ⟨x,y,hx,Or.inl rfl,hne,hp,fun S hh h' => h3 S _ h.aC hh _ g.uc h',ha⟩
  exact ⟨x,z,hx,Or.inr rfl,hne,hp,fun S hh h' => h3 S _ h.aC hh _ g.vc h',ha⟩

end
end Gap.Shore
