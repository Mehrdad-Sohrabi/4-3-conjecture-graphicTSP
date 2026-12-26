import Gap.AdaptiveMarked

/-! # Reductions which preserve an odd ring, and single-site reductions -/
noncomputable section
namespace Gap.Adaptive.Marked
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V}
    {p a x y i j u v : V} {S T C : Finset V}

lemma switch (s : Strict G p a) : Strict G a p := by
  obtain ⟨m,n,hm,hn,hb⟩ := s
  exact ⟨m,n,hm,Network.switch hn,hb⟩

lemma off (hpa : p ≠ a) (h : Conditions G C p a)
    (f : Shore.Fork G C p u v) (g : Shore.Fork G C a x y) :
    ∃ H, Reduced G H p a ∧ ∀ i, i ≠ p → i ≠ a → i ≠ u → i ≠ v → i ≠ x → i ≠ y →
      ∀ j, G.Adj i j → H.Adj i j := by

  by_cases he : (∃ S : Finset V, p ∈ S ∧ a ∉ S ∧ d G S = 2) ∨ ¬ G.Adj a p
  · obtain ⟨i,j,hi,hj,hne,hs,ht,ha⟩ := Shore.two hpa h f g (he.imp_right (fun hh => ⟨fun e => hh (e ▸ g.left),fun e => hh (e ▸ g.right)⟩))
    have hpi : G.Adj p i := hi.elim (fun e => e.symm ▸ f.left) (fun e => e.symm ▸ f.right)
    have haj : G.Adj a j := hj.elim (fun e => e.symm ▸ g.left) (fun e => e.symm ▸ g.right)
    have hx : i ≠ a ∧ j ≠ p := by
      rcases he with ⟨A,hp,ho,h2⟩|hn
      · have hiA : i ∈ A := by by_contra hi; have := hs A hp hi;omega
        have hjA : j ∉ A := by
          intro hh
          have ht' := ht Aᶜ (mem_compl.mpr ho) (by simpa)
          rw [Shore.flip] at ht'
          omega
        exact ⟨ne_of_mem_of_not_mem hiA ho,(ne_of_mem_of_not_mem hp hjA).symm⟩
      exact ⟨fun hia => hn (hia ▸ hpi.symm),fun hjp => hn (hjp ▸ haj)⟩
    have haj' : (breakAt G p i).Adj a j :=
      ⟨haj,fun e => hpa e.1.symm,fun e => hx.2 e.2⟩
    refine ⟨_,⟨(break_le _ _ _).trans (break_le _ _ _),ha.delete hs ht h.base hpi haj',?_,?_⟩,?_⟩
    · rw [← Shore.singleton,Shore.away haj' hpa hx.2,ends hpi f.deg]
    · rw [← Shore.singleton,ends haj' (by rw [Shore.away hpi hpa.symm hx.1,g.deg])]
    intro k hkp hka hku hkv hkx hky l hl
    exact ⟨⟨hl,fun he => hkp he.1,fun he => (show k ≠ i by grind) he.1⟩,
      fun he => hka he.1,fun he => (show k ≠ j by grind) he.1⟩
  have h3 := thick h (fun hh => he (Or.inl hh))
  have hap : G.Adj a p := Classical.byContradiction (fun h => he (Or.inr h))
  have hs : Safe G p a := fun A hi hj => h3 A _ h.pC hi _ h.aC hj
  refine ⟨_,⟨break_le _ p a,hs.delete h.base hap.symm,?_,?_⟩,?_⟩
  · rw [← Shore.singleton,ends hap.symm f.deg]
  · have hb := break_eq hap.symm {a}
    simp [hpa] at hb
    rw [← Shore.singleton]
    have := g.deg
    omega

  intro k hkp hka _ _ _ _ l hl
  exact ⟨hl,fun he => hkp he.1,fun he => hka he.1⟩

variable (h : Marked G p a C F)
include h

lemma both_two (hp : (neigh G p).card = 2) (ha : (neigh G a).card = 2) : Strict G p a :=
  Source.Piece.strict ⟨h.distinct,h.base,h.sub,hp,ha,h.third⟩ h.noncycle

lemma one_corner (hp : (neigh G p).card = 3) (ha : (neigh G a).card = 2)
    (hac : a ∈ C) : Strict G p a := by
  have s : SingleSite G p a C := by
    refine ⟨⟨h.cubic _ hp,hac,h.base,?_⟩,h.sub,hp,ha,h.cubic,?_⟩
    · intro S h₁ h₂ i hi hm
      exact h.third S h₁ h₂ i hm
        (h.corners i hi (ne_of_mem_of_not_mem hm h₁) (ne_of_mem_of_not_mem hm h₂))
    intro i hi hn
    by_cases he : i = p
    · exact he.symm ▸ hp
    exact h.corners _ hi he hn
  obtain ⟨u,v,huv,hu,hv⟩ := h.two_neighbours (h.cubic _ hp)
  obtain ⟨w,z,hwz,hw,hz⟩ := h.two_neighbours hac
  exact s.strict ⟨by rw [Shore.singleton,hp],h.host hu,h.host hv,huv,
    h.red _ _ hu.symm,h.red _ _ hv.symm⟩
    (fun _ => ⟨w,h.red _ _ hw.symm,z,h.red _ _ hz.symm,hwz,h.host hw,h.host hz⟩)
    (fun x _ hpx i hi hi' _ => h.triangles i x p hi' hpx.symm hi)

lemma preserved (hr : Reduced G H p a) (hi : i ∈ C)
    (keep : ∀ j, F.Reachable i j → j ≠ p ∧ j ≠ a ∧ ∀ v, G.Adj j v → H.Adj j v) :
    Strict G p a := by
  obtain ⟨r,n,ho,he,hw⟩ := h.cycle hi
  refine untouched_after_deletion h.sub h.distinct hr (r:=r) (n:=n) ⟨ho,he,?_⟩
  intro k hk
  obtain ⟨hp,ha,hs⟩ := keep _ (hw _ hk).1
  refine ⟨Or.inr (Or.inr ?_),hs _ (h.host (hw _ hk).2)⟩
  have hh : neigh H (r k) = neigh G (r k) := by
    ext v
    rw [mem_neigh,mem_neigh]
    exact ⟨fun e => hr.1 e,hs v⟩
  rw [hh,h.corners _ (h.red _ _ (hw _ hk).2) hp ha]

lemma all_cubic (hp : (neigh G p).card = 3) (ha : a ∈ C → (neigh G a).card = 3) :
    ∀ i ∈ C, (neigh G i).card = 3 := by
  intro i hi
  by_cases e : i = p
  · exact e.symm ▸ hp
  by_cases f : i = a
  · subst i;exact ha hi
  exact h.corners _ hi e f

lemma one (hp : (neigh G p).card = 3) (ha : (neigh G a).card = 2) : Strict G p a := by
  by_cases hac : a ∈ C
  · exact h.one_corner hp ha hac
  obtain ⟨i,hi,hout⟩ := h.other (h.all_cubic hp (fun hm => (hac hm).elim)) (h.cubic _ hp)
  obtain ⟨u,v,f,hu,hv⟩ := h.fork hp
  obtain ⟨x,hx,hs⟩ : ∃ x, F.Adj p x ∧ Safe G p x :=
    (Shore.one h.conditions f).elim (fun he => ⟨u,hu,he⟩) (fun he => ⟨v,hv,he⟩)
  have hxa := ne_of_mem_of_not_mem (h.red _ _ hx.symm) hac
  have hr : Reduced G (breakAt G p x) p a :=
    ⟨break_le _ _ _,hs.delete h.base (h.host hx),
      by rw [← Shore.singleton,Shore.ends (h.host hx) f.deg],
      by rw [← Shore.singleton,Shore.away (h.host hx) h.distinct.symm hxa,Shore.singleton,ha]⟩
  apply h.preserved hr hi
  intro j hj
  have hjp : j ≠ p := fun e => hout (e ▸ hj.symm)
  have hjx : j ≠ x := fun e => hout (hx.reachable.trans (e ▸ hj.symm))
  exact ⟨hjp,ne_of_mem_of_not_mem (h.part hi (orbit_mem.mpr hj)) hac,
    fun _ he => ⟨he,fun e => hjp e.1,fun e => hjx e.1⟩⟩

lemma outside (hp : (neigh G p).card = 3) (ha : (neigh G a).card = 3) (hi : i ∈ C)
    (hp' : ¬ F.Reachable p i) (ha' : ¬ F.Reachable a i) : Strict G p a := by
  obtain ⟨u,v,f,hu,hv⟩ := h.fork hp
  obtain ⟨x,y,g,hx,hy⟩ := h.fork ha
  obtain ⟨H,hr,keep⟩ := off h.distinct h.conditions f g
  apply h.preserved hr hi
  intro j hj
  have hjp : j ≠ p := fun e => hp' (e ▸ hj.symm)
  have hja : j ≠ a := fun e => ha' (e ▸ hj.symm)
  exact ⟨hjp,hja,keep j hjp hja
    (fun e => hp' (hu.reachable.trans (e ▸ hj.symm)))
    (fun e => hp' (hv.reachable.trans (e ▸ hj.symm)))
    (fun e => ha' (hx.reachable.trans (e ▸ hj.symm)))
    (fun e => ha' (hy.reachable.trans (e ▸ hj.symm)))⟩

lemma same (hp : (neigh G p).card = 3) (ha : (neigh G a).card = 3)
    (he : F.Reachable p a) : Strict G p a := by
  obtain ⟨i,hi,hn⟩ := h.other (h.all_cubic hp (fun _ => ha)) (h.cubic _ hp)
  exact h.outside hp ha hi hn (fun hj => hn (he.trans hj))

end Gap.Adaptive.Marked
