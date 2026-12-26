import Gap.AdaptiveRedSites

/-! # In the absence of a strict saving, the two sites are matched -/
noncomputable section
namespace Gap.Adaptive
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V}
    {p a x y i j b c : V} {S T C : Finset V}

namespace TwoRings
variable (h : TwoRings G p a C F)
include h

lemma neighbours (f : Pick F p x b) : neigh F p = {x,b} :=
  (eq_of_subset_of_card_le (insert_subset (mem_neigh.mpr f.cut)
    (singleton_subset_iff.mpr (mem_neigh.mpr f.keep))) (by rw [h.two _ h.pc,card_pair f.ne])).symm

lemma options (f : Pick F p x b) {i : V} (he : F.Adj p i) : i = x ∨ i = b := by
  have hm := mem_neigh.mpr he
  rwa [h.neighbours f,mem_insert,mem_singleton] at hm

lemma both (t : Trim G H p a x y) (f : Pick F p x b) (g : Pick F a y c)
    (hn : ¬Strict G p a) :
    ∃ S, p ∈ S ∧ a ∈ S ∧ x ∉ S ∧ b ∉ S ∧ y ∉ S ∧ c ∉ S ∧ d H S = 2 := by
  obtain ⟨S,hp,ha,hb,hs⟩ := t.need h.sub h.distinct f.keep.ne (h.not_a f.keep).symm hn
  obtain ⟨T,ha',hp',hc,ht⟩ := t.rev.need h.sub h.distinct.symm g.keep.ne
    (h.rev.not_a g.keep).symm (fun hh => hn (Marked.switch hh))
  obtain ⟨hx,hy⟩ := h.need_both t f g.cut hp ha hb hs
  obtain ⟨hy',hx'⟩ := h.rev.need_both t.rev g f.cut ha' hp' hc ht
  refine ⟨Sᶜ ∩ Tᶜ,by simp [hp,hp'],by simp [ha,ha'],by simp [hx],by simp [hb],
    by simp [hy],by simp [hc],?_⟩
  have h₃ := Shore.submod H S T
  have h₁ := t.red.2.1 (S ∩ T) x (mem_univ _) (by simp [hx,hx']) p (mem_univ _) (by simp [hp])
  have h₂ := t.red.2.1 (Sᶜ ∩ Tᶜ) p (mem_univ _) (by simp [hp,hp']) x (mem_univ _) (by simp [hx])
  omega

lemma alone (t : Trim G H p a x y) (f : Pick F p x b) (g : Pick F a y c)
    (hp : p ∈ S) (ha : a ∈ S) (hx : x ∉ S) (hb : b ∉ S) (hy : y ∉ S) (hc : c ∉ S)
    (hs : d H S = 2) : ∀ i ∈ S, ∀ j ∈ S, ¬ F.Adj i j := by
  have no (i) (hi : i ∈ S) : ¬ F.Adj p i ∧ ¬ F.Adj a i := by
    exact ⟨fun e => (h.options f e).elim (ne_of_mem_of_not_mem hi hx) (ne_of_mem_of_not_mem hi hb),
      fun e => (h.rev.options g e).elim (ne_of_mem_of_not_mem hi hy) (ne_of_mem_of_not_mem hi hc)⟩
  let A : Finset V := {p,a}
  let B := S \ A
  have hA : A ⊆ S := insert_subset hp (singleton_subset_iff.mpr ha)
  have hB : B ⊆ S := sdiff_subset
  have hz : flow F A S = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    apply ite_eq_right
    simp only [A,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact (no j hj).1
    exact (no j hj).2
  have zero (T : Finset V) (ht : T ⊆ S) : flow F A T = 0 :=
    Nat.eq_zero_of_le_zero ((show flow F A T ≤ flow F A S from
      sum_le_sum fun _ _ => sum_le_sum_of_subset ht).trans hz.le)
  have dA : d F A = 4 := by
    have hdeg := degree_sum F A
    have hh : (∑ i ∈ A, (neigh F i ∩ A).card) = flow F A A := by
      apply sum_congr rfl
      intro i _
      rw [show neigh F i ∩ A = A.filter (F.Adj i) by ext;simp [and_comm],card_filter]
      rfl
    rw [hh,zero _ hA,show A = {p,a} from rfl,sum_pair h.distinct,h.two _ h.pc,h.two _ h.ac] at hdeg
    exact (show d F {p,a} = 4 by omega)
  have hd : d F B = 0 := by
    have hle := monotone h.host S
    have hh := t.scale S
    simp [hp,hx,ha,hy,hs] at hh
    have hpart := Shore.partition F (show Disjoint A B from disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha)
    rw [show A ∪ B = S from union_sdiff_of_subset hA,dA,zero B hB] at hpart
    omega
  intro i hi j hj he
  have hm : i ∈ B := mem_sdiff.mpr ⟨hi,by
    simp only [A,mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact (no _ hj).1 he
    exact (no _ hj).2 he⟩
  rcases h.cover i (h.red _ _ he) with hh|hh
  · exact (mem_sdiff.mp (stays hd hm hh.symm)).2 (by simp [A])
  exact (mem_sdiff.mp (stays hd hm hh.symm)).2 (by simp [A])

lemma matched (hn : ¬ Strict G p a) : (G \ F).Reachable p a := by
  obtain ⟨x,b,f,hs⟩ := h.choose
  obtain ⟨y,c,g,ht⟩ := h.rev.choose
  obtain ⟨H,t⟩ := h.trim f.cut g.cut hs ht
  obtain ⟨S,hp,ha,hx,hb,hy,hc,hd⟩ := h.both t f g hn
  have no := h.alone t f g hp ha hx hb hy hc hd
  have he := Small.path t.red.2.1 hd hp ha
  let L : H.induce (↑S : Set V) →g (G \ F) :=
    ⟨Subtype.val,fun {i j} e => ⟨t.red.1 e,no i.val i.property j.val j.property⟩⟩
  exact he.map L

lemma safe (hm : (G \ F).Reachable p a) (he : F.Adj p x) : Safe G p x := by
  intro S hp hx
  by_contra! hn
  obtain ⟨ha,hs⟩ := h.conditions.separates (by simp [h.red _ _ he.symm]) hp hx hn
  have all (i) (hi : (G \ F).Reachable p i) : i ∈ S := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hi
    induction hi with
    | refl => exact hp
    | tail _ hh ih =>
      by_contra hy
      exact hh.2 (h.nonred hp ha hs ih hy hh.1)
  exact ha (all _ hm)

end TwoRings
end Gap.Adaptive
