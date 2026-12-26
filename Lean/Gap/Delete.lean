import Gap.Choice
import Gap.Lines
import Gap.Terminal

/-! # Deleting the chosen incident edges

The selected edges are deleted on the original simple graph, before
suppression. The resulting graph has all nontrivial cuts of size at
least two, so the subcubic pieces remain nonseparable.
-/
open Finset
open scoped Classical
namespace Gap.Shore
open Lines Slots
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {G H : SimpleGraph V} {C A : Finset V} {p a u v x y : V}

theorem singleton (G : SimpleGraph V) (p : V) : d G {p} = (neigh G p).card := by
  unfold d cut
  rw [sum_singleton,compl_eq_univ_sdiff,sdiff_singleton_eq_erase]
  have he := sum_erase_add univ (m G p) (mem_univ p)
  have hz : m G p p = 0 := by simp [m]
  rw [hz,add_zero] at he
  rw [he]
  simp only [neigh,card_filter,m]

theorem nonseparable (hg : ConnectedOn G univ 2) (hd : Subcubic G) : TwoConnected G := by
  intro r S hr hs ht
  by_contra! h
  let T := Sᶜ.erase r
  have he : flow G S T = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    exact ite_eq_right (h i hi j (mem_compl.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1)
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj,hjr⟩ := ht
  have hh := hg S i (mem_univ _) hi r (mem_univ _) hr
  have ht' := hg T j (mem_univ _) (mem_erase.mpr ⟨hjr,mem_compl.mpr hj⟩)
    r (mem_univ _) (notMem_erase _ _)
  have hdis : Disjoint S T := disjoint_compl_right.mono_right (erase_subset _ _)
  have hpart := partition G hdis
  have hu : S ∪ T = ({r} : Finset V)ᶜ := by ext w; simp [T];grind
  rw [hu,flip,singleton,he] at hpart
  have hrd : (neigh G r).card ≤ 3 := hd r
  omega

omit [Fintype V] [DecidableEq V] in
theorem break_le (G : SimpleGraph V) (p x : V) : breakAt G p x ≤ G :=
  fun _ _ h => h.1

theorem break_eq (he : G.Adj p x) (A : Finset V) :
    d G A = d (breakAt G p x) A + (if (p ∈ A ↔ x ∈ A) then 0 else 1) := by
  have hm (i j : V) : m G i j = m (breakAt G p x) i j +
      (if i = p then if j = x then 1 else 0 else 0) +
      (if i = x then if j = p then 1 else 0 else 0) := by
    have := he.ne
    have := he.symm
    simp only [m,breakAt]
    split_ifs <;> grind
  unfold d cut
  simp_rw [hm]
  by_cases hp : p ∈ A <;> by_cases hx : x ∈ A <;>
    simp [sum_add_distrib,hp,hx, sum_ite_irrel]

theorem Safe.cross (hs : Safe G p x) (A : Finset V) (hn : ¬ (p ∈ A ↔ x ∈ A)) :
    3 ≤ d G A := by
  by_cases hp : p ∈ A
  · exact hs A hp (by tauto)
  rw [← flip]
  exact hs _ (mem_compl.mpr hp) (by simp;tauto)

theorem Safe.delete (hs : Safe G p x) (hg : ConnectedOn G univ 2) (he : G.Adj p x) :
    ConnectedOn (breakAt G p x) univ 2 := by
  intro A i hi hiA j hj hjA
  have h := hg A i hi hiA j hj hjA
  have hh := break_eq he A
  split at hh
  · omega
  · rename_i hn
    have := hs.cross A hn
    omega

theorem Apart.delete (ha : Apart G p x a y) (hs : Safe G p x) (ht : Safe G a y)
    (hg : ConnectedOn G univ 2) (he : G.Adj p x) (hf : (breakAt G p x).Adj a y) :
    ConnectedOn (breakAt (breakAt G p x) a y) univ 2 := by
  apply Safe.delete _ (hs.delete hg he) hf
  intro A haA hyA
  have h := ht A haA hyA
  have hh := break_eq he A
  split at hh
  · omega
  · rename_i hn
    suffices 4 ≤ d G A by omega
    by_cases hp : p ∈ A
    · exact ha A hp (by tauto) (by tauto)
    rw [← flip]
    exact ha _ (mem_compl.mpr hp) (by simp;tauto) (by simp [haA,hyA])

omit [DecidableEq V] in
theorem down (hg : Subcubic G) (h : H ≤ G) : Subcubic H :=
  fun i => (card_le_card (show neigh H i ⊆ neigh G i from
    fun _ he => mem_neigh.mpr (h (mem_neigh.mp he)))).trans (hg i)

def Reduced (G H : SimpleGraph V) (p a : V) : Prop :=
  H ≤ G ∧ ConnectedOn H univ 2 ∧ (neigh H p).card = 2 ∧ (neigh H a).card = 2

theorem ends (h : G.Adj p x) (hp : d G {p} = 3) :
    d (breakAt G p x) {p} = 2 := by
  have he := break_eq h {p}
  simp [h.ne.symm] at he
  omega

theorem away (h : G.Adj p x) (ha : a ≠ p) (hx : x ≠ a) :
    d (breakAt G p x) {a} = d G {a} := by
  simpa [ha.symm,hx] using (break_eq h {a}).symm

theorem pair (hpa : p ≠ a) (h : Conditions G C p a)
    (f : Fork G C p u v) (g : Fork G C a x y) :
    ∃ H, Reduced G H p a := by
  by_cases he : (∃ S : Finset V, p ∈ S ∧ a ∉ S ∧ d G S = 2) ∨ ¬ G.Adj a p
  · obtain ⟨i,j,hi,hj,hne,hs,ht,ha⟩ := two hpa h f g (he.imp_right (fun hh => ⟨fun e => hh (e ▸ g.left),fun e => hh (e ▸ g.right)⟩))
    have hpi : G.Adj p i := hi.elim (fun e => e.symm ▸ f.left) (fun e => e.symm ▸ f.right)
    have haj : G.Adj a j := hj.elim (fun e => e.symm ▸ g.left) (fun e => e.symm ▸ g.right)
    have hx : i ≠ a ∧ j ≠ p := by
      rcases he with ⟨A,hp,ho,h2⟩|hn
      · have hiA : i ∈ A := by by_contra hi; have := hs A hp hi;omega
        have hjA : j ∉ A := by
          intro hh
          have ht' := ht Aᶜ (mem_compl.mpr ho) (by simpa)
          rw [flip] at ht'
          omega
        exact ⟨ne_of_mem_of_not_mem hiA ho,(ne_of_mem_of_not_mem hp hjA).symm⟩
      exact ⟨fun hia => hn (hia ▸ hpi.symm),fun hjp => hn (hjp ▸ haj)⟩
    have haj' : (breakAt G p i).Adj a j :=
      ⟨haj,fun e => hpa e.1.symm,fun e => hx.2 e.2⟩
    refine ⟨_,(break_le _ _ _).trans (break_le _ _ _),ha.delete hs ht h.base hpi haj',?_,?_⟩
    · rw [← singleton,away haj' hpa hx.2,ends hpi f.deg]
    · rw [← singleton,ends haj' (by rw [away hpi hpa.symm hx.1,g.deg])]
  have h3 := thick h (fun hh => he (Or.inl hh))
  have hap : G.Adj a p := Classical.byContradiction (fun h => he (Or.inr h))
  have hs : Safe G p a := fun A hi hj => h3 A _ h.pC hi _ h.aC hj
  refine ⟨_,break_le _ p a,hs.delete h.base hap.symm,?_,?_⟩
  · rw [← singleton,ends hap.symm f.deg]
  · have hb := break_eq hap.symm {a}
    simp [hpa] at hb
    rw [← singleton]
    have := g.deg
    omega

theorem single (hpa : p ≠ a) (h : Conditions G C p a)
    (f : Fork G C p u v) (hg : d G {a} = 2) : ∃ H, Reduced G H p a := by
  have other (i : V) (hi : i ∈ C) (he : G.Adj p i) (ha : G.Adj p a) (hne : i ≠ a) :
      Safe G p i := by
    intro S hp hiS
    by_contra! hh
    obtain ⟨haS,h2⟩ := h.separates hi hp hiS hh
    have hlt := transfer G hp hiS haS hne he ha f.deg
    by_cases hne : (S.erase p).Nonempty
    · obtain ⟨w,hw⟩ := hne
      have := h.base _ w (mem_univ _) hw p (mem_univ _) (notMem_erase _ _)
      omega
    rw [← insert_erase hp,not_nonempty_iff_eq_empty.mp hne,insert_empty_eq,f.deg] at h2
    omega
  obtain ⟨i,hi,he,hs⟩ : ∃ i, i ≠ a ∧ G.Adj p i ∧ Safe G p i := by
    by_cases hu : u = a
    · subst u
      exact ⟨v,f.diff.symm,f.right,other v f.vc f.right f.left f.diff.symm⟩
    by_cases hv : v = a
    · subst v
      exact ⟨u,f.diff,f.left,other u f.uc f.left f.right f.diff⟩
    exact (one h f).elim (fun s => ⟨u,hu,f.left,s⟩) (fun s => ⟨v,hv,f.right,s⟩)
  refine ⟨_,break_le _ _ _,hs.delete h.base he,?_,?_⟩
  · rw [← singleton,ends he f.deg]
  · rw [← singleton,away he hpa.symm hi,hg]

/-- Each endpoint either already has degree two or has the two marked
neighbors given by its ring. The opposite terminal may be one of them. -/
def Site (G : SimpleGraph V) (C : Finset V) (p : V) :=
  d G {p} = 2 ∨ ∃ u v, Fork G C p u v

theorem reduce (hpa : p ≠ a) (h : Conditions G C p a) (hp : Site G C p)
    (ha : Site G C a) : ∃ H, Reduced G H p a := by
  rcases hp with hp|⟨u,v,f⟩ <;> rcases ha with ha|⟨x,y,g⟩
  · exact ⟨G,le_rfl,h.base,by rwa [← singleton],by rwa [← singleton]⟩
  · obtain ⟨H,hh,hc,h₁,h₂⟩ := single hpa.symm h.rev g hp
    exact ⟨H,hh,hc,h₂,h₁⟩
  · exact single hpa h f ha
  · exact pair hpa h f g

theorem lift_states {c o : V → V → ℕ} (h : H ≤ G) (hc : Tour H c) (ho : OpenTour H p a o) :
    Tour G c ∧ OpenTour G p a o :=
  ⟨hc.mono h, ho.symm,fun i j hij => ho.supp i j fun he => hij (h he),ho.odd,ho.conn⟩

theorem basic (hg : Subcubic G) (hpa : p ≠ a) (h : Conditions G C p a)
    (hp : Site G C p) (ha : Site G C a) :
    ∃ c o, Tour G c ∧ OpenTour G p a o ∧
      length c + 2 * length o ≤ 4 * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨H,hh,hc,h₁,h₂⟩ := reduce hpa h hp ha
  have hd := down hg hh
  obtain ⟨c,o,he,ho,hcost⟩ := two_terminal (nonseparable hc hd) hd hpa h₁ h₂
  obtain ⟨he',ho'⟩ := lift_states hh he ho
  exact ⟨c,o,he',ho',hcost⟩

end
end Gap.Shore
