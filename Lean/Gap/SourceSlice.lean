import Gap.SourceBranch

/-!
# Ordering a chosen component before either exit

Contract the complement of the component for the first order, then
keep the relative order of the remaining vertices from a global order.
-/
noncomputable section
namespace Gap.Source

open Finset Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p c a x y : V} {C U : Finset V}
    {L : Exterior X V D} {d e : D}

structure Slice (G : SimpleGraph V) (p a : V) (U : Finset V) : Prop where
  inside : ∀ i ∈ U, Inner p a i
  closed : ∀ i ∈ U, ∀ j, Inner p a j → G.Adj i j → j ∈ U
  connected : ∀ P : V → Prop, (∀ i ∈ U, ∀ j ∈ U, G.Adj i j → (P i ↔ P j)) →
    ∀ i ∈ U, ∀ j ∈ U, P i ↔ P j

namespace Slice

def collapse (U : Finset V) (i : V) : Option ↥U :=
  if h : i ∈ U then some ⟨i,h⟩ else none

omit [Fintype V] in
@[simp] theorem nil {i : V} : collapse U i = none ↔ i ∉ U := by
  unfold collapse
  split <;> simp_all

omit [Fintype V] in
theorem unique {i j : V} (hi : i ∈ U) (he : collapse U i = collapse U j) : i = j := by
  unfold collapse at he
  split_ifs at he; grind

def graph (G : SimpleGraph V) (U : Finset V) : SimpleGraph (Option ↥U) where
  Adj i j := i ≠ j ∧ ∃ x y, G.Adj x y ∧ collapse U x = i ∧ collapse U y = j
  symm := ⟨fun _ _ ⟨hn,x,y,he,hx,hy⟩ => ⟨hn.symm,y,x,he.symm,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable (h : Slice G p a U)
include h

theorem quotient (hg : TwoConnected G) : TwoConnected (graph G U) := by
  have onto : Function.Surjective (collapse U) := by
    rintro (_|⟨i,hi⟩)
    · exact ⟨p,nil.mpr (fun hp => (h.inside _ hp).1 rfl)⟩
    exact ⟨i,by simp [collapse,hi]⟩
  intro z S hz hs ho
  by_contra! hno
  let P := fun i => collapse U i ∈ S
  have edge (i j : V) (hi : collapse U i ≠ z) (hj : collapse U j ≠ z) (he : G.Adj i j) :
      P i ↔ P j := by
    by_cases heq : collapse U i = collapse U j
    · unfold P; rw [heq]
    exact ⟨fun hx => by_contra fun hy => hno _ hx _ hy hj ⟨heq,i,j,he,rfl,rfl⟩,
      fun hy => by_contra fun hx => hno _ hy _ hx hi ⟨Ne.symm heq,j,i,he.symm,rfl,rfl⟩⟩
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy,hy'⟩ := ho
  obtain ⟨i,rfl⟩ := onto x
  obtain ⟨j,rfl⟩ := onto y
  have hi := ne_of_mem_of_not_mem hx hz
  obtain ⟨r,rfl⟩ := onto z
  by_cases hr : r ∈ U
  · let T := univ.filter P
    have mem (v : V) : v ∈ T ↔ P v := by simp [T]
    obtain ⟨u,hu,v,hv,hvr,he⟩ := hg r T (fun hr => hz ((mem _).mp hr))
      ⟨i,(mem _).mpr hx⟩ ⟨j,fun ht => hy ((mem _).mp ht),fun e => hy' (congrArg _ e)⟩
    exact hv ((mem _).mpr ((edge _ _ (ne_of_mem_of_not_mem ((mem _).mp hu) hz)
      (fun eq => hvr (unique hr eq.symm).symm) he).mp ((mem _).mp hu)))
  rw [nil.mpr hr] at edge hi hy'
  have hh := h.connected P (fun x hx y hy => edge _ _ (by simpa) (by simpa))
    i (by simpa using hi) j (by simpa using hy')
  exact hy (hh.mp hx)

theorem initial (hg : TwoConnected G) (hc : c ∈ U) (h₂ : (neigh G c).card = 2)
    (ha : (neigh G a \ U).Nonempty) :
    ∃ f : V → ℕ, Function.Injective f ∧
      (∀ i, i ≠ p → ∃ j, G.Adj i j ∧ f j < f i) ∧
      (∀ i, i ≠ c → i ≠ p → ∃ j, G.Adj i j ∧ f i < f j) ∧
      (∀ i ∈ U, ∀ j ∉ U, f j < f i) ∧
      ∀ i ∉ U, i ≠ a → p ≠ a → f i < f a := by
  have hcp := (h.inside _ hc).1
  have hap : a ∉ U := fun h' => (h.inside _ h').2 rfl
  have hn : (neigh G c).Nonempty := card_pos.mp (by omega)
  obtain ⟨g,hg',hd,hu⟩ := Terminal.st hg hcp hn
  obtain ⟨m,_,hm⟩ := exists_max_image univ g ⟨p,mem_univ _⟩
  have lowest (i) (hi : i ≠ p) : g p < g i := by
    obtain ⟨x,_,hx⟩ := exists_min_image univ g ⟨p,mem_univ _⟩
    have he : x = p := by
      by_contra h'
      obtain ⟨y,_,hy⟩ := hd _ h'
      exact hy.not_ge (hx y (mem_univ _))
    subst x
    exact lt_of_le_of_ne (hx _ (mem_univ _)) (hg'.ne hi.symm)
  have below (i) (hi : i ∉ U) (hia : i ≠ a) (hpa : p ≠ a) : g i < g a := by
    let T := Uᶜ
    obtain ⟨x,hx,hmax⟩ := exists_max_image T g ⟨a,mem_compl.mpr hap⟩
    have he : x = a := by
      by_contra hxa
      have hxp : x ≠ p := by
        intro e
        subst x
        exact (lowest _ hpa.symm).not_ge (hmax _ (mem_compl.mpr hap))
      obtain ⟨y,hy,hxy⟩ := hu x (ne_of_mem_of_not_mem hc (mem_compl.mp hx)).symm hxp
      exact hxy.not_ge (hmax y (mem_compl.mpr fun h' =>
        mem_compl.mp hx (h.closed _ h' _ ⟨hxp,hxa⟩ hy.symm)))
    subst x
    exact lt_of_le_of_ne (hmax _ (mem_compl.mpr hi)) (hg'.ne hia)
  have away (i) (hi : i ∈ U) : collapse U i ≠ none := by simpa
  have hn' : (neigh (graph G U) (collapse U c)).Nonempty := by
    obtain ⟨j,hj⟩ := hn
    have he := mem_neigh.mp hj
    exact ⟨collapse U j,mem_neigh.mpr ⟨fun h => he.ne (unique hc h),c,j,he,rfl,rfl⟩⟩
  obtain ⟨k,hk,hl,hr⟩ := Terminal.st (h.quotient hg) (away _ hc) hn'
  have bot (i) : k none ≤ k i := by
    obtain ⟨x,_,hx⟩ := exists_min_image univ k ⟨none,mem_univ _⟩
    have he : x = none := by
      by_contra h'
      obtain ⟨y,_,hy⟩ := hl _ h'
      exact hy.not_ge (hx y (mem_univ _))
    subst x
    exact hx _ (mem_univ _)
  let f := fun i => if i ∈ U then g m + 1 + k (collapse U i) else g i
  have above (i j) (hi : i ∈ U) (hj : j ∉ U) : f j < f i := by
    simp only [f,ite_eq_left hi,ite_eq_right hj]
    have := hm j (mem_univ _)
    omega
  have last (i) (hi : i ∉ U) (hia : i ≠ a) (hpa : p ≠ a) : f i < f a := by
    simpa [f,hi,hap] using below _ hi hia hpa
  refine ⟨f,?_,?_,?_,fun i hi j => above i j hi,last⟩
  · intro i j he
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · simp only [f,ite_eq_left hi,ite_eq_left hj,add_right_inj] at he
      exact unique hi (hk he)
    · exact ((above _ _ hi hj).ne he.symm).elim
    · exact ((above _ _ hj hi).ne he).elim
    · simp only [f,ite_eq_right hi,ite_eq_right hj] at he
      exact hg' he
  · intro i hip
    by_cases hi : i ∈ U
    · obtain ⟨j,⟨_,x,y,hxy,hx,rfl⟩,ht⟩ := hl _ (away _ hi)
      refine ⟨y,(unique hi hx.symm).symm ▸ hxy,?_⟩
      by_cases hy : y ∈ U
      · simpa [f,hi,hy]
      exact above _ _ hi hy
    by_cases hia : i = a
    · subst i
      obtain ⟨j,hj⟩ := ha
      obtain ⟨he,hn⟩ := mem_sdiff.mp hj
      have hadj := mem_neigh.mp he
      exact ⟨j,hadj,by simpa [f,hi,hn] using below _ hn hadj.ne.symm hip.symm⟩
    obtain ⟨j,hj,ht⟩ := hd _ hip
    have hn : j ∉ U := fun h' => hi (h.closed _ h' _ ⟨hip,hia⟩ hj.symm)
    exact ⟨j,hj,by simpa [f,hi,hn]⟩
  intro i hic hip
  by_cases hi : i ∈ U
  · obtain ⟨j,⟨_,x,y,hxy,hx,rfl⟩,ht⟩ := hr _ (fun e => hic (unique hi e)) (away _ hi)
    have hy : y ∈ U := by
      by_contra hno
      rw [nil.mpr hno] at ht
      exact ht.not_ge (bot _)
    exact ⟨y,(unique hi hx.symm).symm ▸ hxy,by simpa [f,hi,hy]⟩
  obtain ⟨j,hj,ht⟩ := hu _ hic hip
  refine ⟨j,hj,?_⟩
  by_cases hj' : j ∈ U
  · exact above _ _ hj' hi
  simpa [f,hi,hj']

theorem order (hg : TwoConnected G) (hc : c ∈ U) (h₂ : (neigh G c).card = 2)
    (ha : (neigh G a \ U).card = 1) :
    ∃ f : V → ℕ, Function.Injective f ∧
      (∀ i, i ≠ p → ∃ j, G.Adj i j ∧ f j < f i) ∧
      (∀ i, i ≠ c → i ≠ p → ∃ j, G.Adj i j ∧ f i < f j) ∧
      ∀ i ∈ U, f a < f i := by
  obtain ⟨f,hf,hl,hu,hb,_⟩ := h.initial hg hc h₂ (card_pos.mp (by omega))
  exact ⟨f,hf,hl,hu,fun i hi => hb i hi a (fun he => (h.inside _ he).2 rfl)⟩

end Slice
end Gap.Source
