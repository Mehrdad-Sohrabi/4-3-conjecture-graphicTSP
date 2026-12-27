import Gap.MissingOrder

/-! # The root and one-site cases with a missing incidence

Order the internal graph toward the prescribed sink. Only its internal
labels change orientation, preserving all exterior labels. Arbitrary
incoming incidences may be present, and the source may have internal
degree three.
-/

namespace Gap.Missing
open Finset Labelled Links Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {G : SimpleGraph V} {a b A B : E → V} {S : Finset V} {s t : V}

abbrev Internal (a b : E → V) (S : Finset V) := {e // a e ∈ S ∧ b e ∈ S}

def induced (a b : E → V) (S : Finset V) : Ends (↥S) (Internal a b S) where
  a e := ⟨a e.val,e.property.1⟩
  b e := ⟨b e.val,e.property.2⟩

def Flip (a b A B : E → V) (S : Finset V) :=
  ∀ e, (A e = a e ∧ B e = b e) ∨
    (A e = b e ∧ B e = a e ∧ a e ∈ S ∧ b e ∈ S)

omit [Fintype E] in
theorem Flip.bridgeless (h : Flip a b A B S) (hb : noBridge a b) : noBridge A B := by
  intro T e ha hz
  have he : ∃ d, d ≠ e ∧ (a d ∈ T ↔ b d ∉ T) := by
    rcases h e with ⟨h₁,h₂⟩|⟨h₁,h₂,_⟩
    · exact hb T e (h₁ ▸ ha) (h₂ ▸ hz)
    · obtain ⟨d,hd,hc⟩ := hb Tᶜ e (mem_compl.mpr (h₂ ▸ hz)) (by simp [← h₁,ha])
      simp only [mem_compl] at hc
      exact ⟨d,hd,by tauto⟩
  obtain ⟨d,hd,hc⟩ := he
  specialize h d
  exact ⟨d,hd,by grind⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem Flip.host (h : Flip a b A B S) (hg : ∀ e, G.Adj (a e) (b e)) (e : E) :
    G.Adj (A e) (B e) := by
  rcases h e with ⟨h₁,h₂⟩|⟨h₁,h₂,_⟩
  · rw [h₁,h₂]; exact hg e
  · rw [h₁,h₂]; exact (hg e).symm

omit [Fintype V] in
theorem Flip.inner_eq (h : Flip a b A B S) (v : V) : inner A B S v = inner a b S v := by
  ext e
  simp [inner,inc]
  specialize h e
  grind

omit [Fintype V] [Fintype E] in
theorem Flip.bypass (h : Flip a b A B S) (hn : Separation.Nonseparable (induced a b S)) :
    Bypass A B S := by
  intro v hv i hi j hj hiv hjv T ht
  apply Separation.two_iff.mp hn.noCut (⟨v,hv⟩ : ↥S) (fun u => u.val ∈ T) _
    ⟨i,hi⟩ ⟨j,hj⟩ (fun e => hiv (congrArg Subtype.val e)) (fun e => hjv (congrArg Subtype.val e))
  intro e he hf
  have he' : a e.val ≠ v := fun hh => he (Subtype.ext hh)
  have hf' : b e.val ≠ v := fun hh => hf (Subtype.ext hh)
  change a e.val ∈ T ↔ b e.val ∈ T
  specialize h e.val
  specialize ht e.val
  grind

omit [Fintype V] in
theorem rank_internal (hg : ∀ e, G.Adj (a e) (b e))
    (hn : Separation.Nonseparable (induced a b S))
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) :
    ∃ (A B : E → V) (f : V → ℕ), Flip a b A B S ∧
      (∀ e, A e ∈ S → B e ∈ S → f (B e) < f (A e)) ∧
      exits A t = univ.filter (fun e => a e = t ∧ b e ∉ S) ∧
      (∀ v ∈ S, v ≠ t → ∃ e ∈ exits A v, B e ∈ S) ∧
      (∀ v ∈ S, v ≠ t → v ≠ s → ∃ e ∈ inner A B S v, B e = v) := by
  let u : ↥S := ⟨s,hs⟩
  let w : ↥S := ⟨t,ht⟩
  obtain ⟨g,hg',down,up⟩ := Separation.bipolar hn
    (show u ≠ w from fun he => hst (congrArg Subtype.val he))
  let f (i : V) := if h : i ∈ S then g ⟨i,h⟩ else 0
  have rank (i : ↥S) : f i.val = g i := by simp [f,i.property]
  let rev (e : E) := a e ∈ S ∧ b e ∈ S ∧ f (a e) < f (b e)
  let A (e : E) := if rev e then b e else a e
  let B (e : E) := if rev e then a e else b e
  have hflip : Flip a b A B S := by
    intro e
    unfold A B rev
    split_ifs <;> grind
  have hd' (e) (he : A e ∈ S) (hf : B e ∈ S) : f (B e) < f (A e) := by
    have h := hflip e
    have ha : a e ∈ S := by grind
    have hb : b e ∈ S := by grind
    have hne : f (a e) ≠ f (b e) := by
      rw [show f (a e) = g ⟨a e,ha⟩ from rank ⟨a e,ha⟩,show f (b e) = g ⟨b e,hb⟩ from rank ⟨b e,hb⟩]
      exact hg'.ne (fun he => (hg e).ne (congrArg Subtype.val he))
    unfold A B rev
    split_ifs <;> grind
  have wedge (i j : ↥S)
      (h : ∃ e, (induced a b S).joins e i j) (hlt : g j < g i) :
      ∃ e, A e = i.val ∧ B e = j.val := by
    obtain ⟨e,he⟩ := h
    have hj : (a e.val = i.val ∧ b e.val = j.val) ∨
        (a e.val = j.val ∧ b e.val = i.val) := by
      simpa [Ends.joins,induced,Subtype.ext_iff] using he
    rw [← rank,← rank] at hlt
    refine ⟨e.val,?_⟩
    have hi := i.property
    have hj' := j.property
    unfold A B rev
    split_ifs <;> grind
  have sink (i : V) (hi : i ∈ S) : f t ≤ f i := by
    obtain ⟨j,hj,hmin⟩ := exists_min_image S f ⟨t,ht⟩
    have he : j = t := by
      by_contra hne
      obtain ⟨k,_,hk⟩ := down ⟨j,hj⟩ (fun he => hne (congrArg Subtype.val he))
      rw [← rank,← rank] at hk
      exact hk.not_ge (hmin _ k.property)
    subst j
    exact hmin _ hi
  have eq : exits A t = univ.filter (fun e => a e = t ∧ b e ∉ S) := by
    ext e
    simp only [exits,mem_filter,mem_univ,true_and]
    have h := hflip e
    constructor
    · intro he
      have hne : B e ∉ S := by
        intro hx
        have := hd' _ (he.symm ▸ ht) hx
        rw [he] at this
        exact this.not_ge (sink _ hx)
      grind
    · grind
  refine ⟨A,B,f,hflip,hd',eq,?_,?_⟩
  · intro v hv hvt
    obtain ⟨j,hj,hlt⟩ := down ⟨v,hv⟩ (fun h => hvt (congrArg Subtype.val h))
    obtain ⟨e,he,he'⟩ := wedge _ _ hj hlt
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,he'.symm ▸ j.property⟩
  · intro v hv hvt hvs
    obtain ⟨j,hj,hlt⟩ := up ⟨v,hv⟩ (fun h => hvs (congrArg Subtype.val h))
    obtain ⟨d,hd⟩ := hj
    obtain ⟨e,he,hb⟩ := wedge j ⟨v,hv⟩ ⟨d,Or.symm hd⟩ hlt
    exact ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inr hb⟩,
      he.symm ▸ j.property,show B e ∈ S by rw [hb]; exact hv⟩,hb⟩

omit [Fintype V] in
/-- Construct the bipolar order and all bypass certificates from the
labelled graph inside S. The sink has at most one external exit label. -/
theorem orient (hg : ∀ e, G.Adj (a e) (b e))
    (hn : Separation.Nonseparable (induced a b S))
    (hd : ∀ v ∈ S, (inner a b S v).card ≤ 3)
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (hout : ∀ e, a e ∈ S → b e ∉ S → a e = t)
    (hlast : (univ.filter fun e => a e = t ∧ b e ∉ S).card ≤ 1) :
    ∃ (A B : E → V) (f : V → ℕ), Flip a b A B S ∧ Bipolar A B S s t ∧
      (∀ e, A e ∈ S → B e ∈ S → f (B e) < f (A e)) ∧
      exits A t = univ.filter (fun e => a e = t ∧ b e ∉ S) := by
  obtain ⟨A,B,f,hflip,hd',eq,hnxt,hpr⟩ := rank_internal hg hn hs ht hst
  refine ⟨A,B,f,hflip,⟨hs,ht,fun e => (hflip.host hg e).ne,hflip.bypass hn,
    fun v hv => by rw [hflip.inner_eq]; exact hd v hv,by rw [eq]; exact hlast,
    ?_,?_,hpr⟩,hd',eq⟩
  · intro v hv hvt e he
    have h := hflip e
    have ha := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inl ha⟩,ha.symm ▸ hv,?_⟩
    specialize hout e
    grind
  · intro v hv hvt
    obtain ⟨e,he,_⟩ := hnxt v hv hvt
    exact ⟨e,he⟩

end
end Gap.Missing
