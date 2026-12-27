import Gap.AdaptiveRedCuts

/-! # Independent safe deletions in the two rings -/
noncomputable section
namespace Gap.Adaptive
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V}
    {p a x y i j b c : V} {S T C : Finset V}

structure Pick (F : SimpleGraph V) (p x b : V) : Prop where
  cut : F.Adj p x
  keep : F.Adj p b
  ne : x ≠ b

omit [Fintype V] [DecidableEq V] in
lemma Pick.swap (f : Pick F p x b) : Pick F p b x := ⟨f.keep,f.cut,f.ne.symm⟩

structure Trim (G H : SimpleGraph V) (p a x y : V) : Prop where
  red : Reduced G H p a
  scale : ∀ S, d G S = d H S + (if (p ∈ S ↔ x ∈ S) then 0 else 1) +
    (if (a ∈ S ↔ y ∈ S) then 0 else 1)
  edges : ∀ i j, H.Adj i j ↔ G.Adj i j ∧ ¬ (i = p ∧ j = x) ∧ ¬ (i = x ∧ j = p) ∧
    ¬ (i = a ∧ j = y) ∧ ¬ (i = y ∧ j = a)

namespace Trim
variable (t : Trim G H p a x y)
include t

lemma rev : Trim G H a p y x :=
  ⟨⟨t.red.1,t.red.2.1,t.red.2.2.2,t.red.2.2.1⟩,
    fun S => by rw [t.scale];omega,fun _ _ => by rw [t.edges];tauto⟩

lemma back (s : Strict H p a) : Strict G p a := by
  obtain ⟨m,n,hm,hn,hb⟩ := s
  obtain ⟨hm',hn'⟩ := lift_states t.red.1 hm hn
  exact ⟨m,n,hm',hn',hb⟩

lemma need (hd : Subcubic G) (hp : p ≠ a) (hb : p ≠ b) (ha : a ≠ b)
    (hn : ¬Strict G p a) : ∃ S, p ∉ S ∧ a ∉ S ∧ b ∈ S ∧ d H S = 2 := by
  by_contra! hh
  have A : ({p,a,b} : Finset V).card = 3 := by simp [hp,hb,ha]
  apply hn
  apply t.back
  apply protected_two_terminal t.red.2.1 (Shore.down hd t.red.1) hp t.red.2.2.1
    t.red.2.2.2 A.ge
  intro S he i hi j hj hi' hj'
  have h₂ := t.red.2.1 S _ (mem_univ _) hi' _ (mem_univ _) hj'
  simp only [mem_insert,mem_singleton] at hi hj
  by_contra! hh'
  have eq : d H S = 2 := by omega
  by_cases h : p ∈ S
  · exact hh Sᶜ (by simp [h]) (by simp; tauto) (by simp;grind) (by rw [Shore.flip,eq])
  exact hh S h (by tauto) (by grind) eq

end Trim

namespace TwoRings
variable (h : TwoRings G p a C F)
include h

lemma not_a (he : F.Adj p x) : x ≠ a := fun eq => h.apart (eq ▸ he.reachable)

lemma diff (he : F.Adj p x) (hf : F.Adj a y) : x ≠ y :=
  fun eq => h.apart (he.reachable.trans (eq.symm ▸ hf.symm.reachable))

lemma choose : ∃ x b, Pick F p x b ∧ Safe G p x := by
  obtain ⟨x,b,f,hx,hb⟩ := h.fork h.hp
  exact (Shore.one h.conditions f).elim
    (fun hs => ⟨x,b,⟨hx,hb,f.diff⟩,hs⟩) (fun hs => ⟨b,x,⟨hb,hx,f.diff.symm⟩,hs⟩)

lemma trim (he : F.Adj p x) (hf : F.Adj a y) (hs : Safe G p x) (ht : Safe G a y) :
    ∃ H, Trim G H p a x y := by
  have hp := h.distinct
  have he' := h.host he
  have hf' : (breakAt G p x).Adj a y :=
    ⟨h.host hf,fun e => hp e.1.symm,fun e => h.not_a he e.1.symm⟩
  have ha : Apart G p x a y := fun S hp hx hy =>
    (h.red_four hp hx he (by tauto) hf).trans (monotone h.host S)
  refine ⟨_,⟨⟨(break_le _ _ _).trans (break_le _ _ _),ha.delete hs ht h.base he' hf',?_,?_⟩,
    fun S => by rw [break_eq he' S,break_eq hf' S];omega,
    fun i j => by simp only [breakAt];tauto⟩⟩
  · rw [← Shore.singleton,Shore.away hf' hp (h.rev.not_a hf),
      ends he' (by rw [Shore.singleton,h.hp])]
  rw [← Shore.singleton,ends hf' (by rw [Shore.away he' hp.symm (h.not_a he),
    Shore.singleton,h.ha])]

lemma need_both (t : Trim G H p a x y) (f : Pick F p x b) (hf : F.Adj a y)
    (hp : p ∉ S) (ha : a ∉ S) (hb : b ∈ S) (hs : d H S = 2) : x ∈ S ∧ y ∈ S := by
  have hd := t.scale S
  have h₃ := h.third S hp ha b hb (h.all _ (h.red _ _ f.keep.symm))
  by_cases hy : y ∈ S
  · by_contra! hn
    have hx : x ∉ S := by tauto
    have h₄ := (h.red_four (mem_compl.mpr hp) (by simpa) f.keep
      (by simp [ha,hy]) hf).trans (monotone h.host _)
    rw [Shore.flip] at h₄
    simp [hp,hx,ha,hy] at hd
    omega
  have hx : x ∈ S := by
    by_contra hx
    simp [hp,hx,ha,hy] at hd
    omega
  have hdeg : d G {p} = 3 := by rw [Shore.singleton,h.hp]
  have hlt := Shore.transfer G (mem_compl.mpr hp) (by simpa : x ∉ Sᶜ)
    (by simpa : b ∉ Sᶜ) f.ne (h.host f.cut) (h.host f.keep) hdeg
  rw [Shore.flip] at hlt
  simp [hp,hx,ha,hy] at hd
  let A := Sᶜ.erase p
  have hpA : p ∉ A := notMem_erase _ _
  have haA : a ∈ A := mem_erase.mpr ⟨h.distinct.symm,mem_compl.mpr ha⟩
  have eq : d G A = 2 := by
    have := h.base A _ (mem_univ _) haA _ (mem_univ _) hpA
    change d G A < _ at hlt
    omega
  have hz := h.rev.together haA hpA eq
  have hs : d F S ≤ d G S := monotone h.host _
  have hl := Shore.partition F (show Disjoint A {p} from disjoint_singleton_right.mpr hpA)
  have hu : A ∪ {p} = Sᶜ := by rw [union_comm,singleton_union,insert_erase (mem_compl.mpr hp)]
  have he : neigh F p = {x,b} :=
    (eq_of_subset_of_card_le (insert_subset (mem_neigh.mpr f.cut)
      (singleton_subset_iff.mpr (mem_neigh.mpr f.keep))) (by rw [h.two _ h.pc,card_pair f.ne])).symm
  have hz' : flow F A {p} = 0 := by
    rw [Shore.swap,flow,sum_singleton]
    apply sum_eq_zero
    intro j hj
    apply ite_eq_right
    intro he'
    have hm := mem_neigh.mpr he'
    rw [he,mem_insert,mem_singleton] at hm
    exact (mem_compl.mp (mem_erase.mp hj).2) (by grind)
  rw [hz,hz',Shore.singleton,h.two _ h.pc,hu,Shore.flip] at hl
  omega

end TwoRings
end Gap.Adaptive
