import Gap.AdaptiveRedPaths

/-! # Finishing the two-ring case with the physical prism -/
noncomputable section
namespace Gap.Adaptive.TwoRings
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {p a x y i j b c : V} {C : Finset V}
variable (h : TwoRings G p a C F)
include h

lemma isolated (hn : ¬ Strict G p a) (u : Pick F p x b) : ¬ (G \ F).Reachable x b := by
  intro hr
  let S := orbit (G \ F) x
  have cx := h.red _ _ u.cut.symm
  have cb := h.red _ _ u.keep.symm
  have hx : x ∈ S := orbit_mem.mpr .rfl
  have hb : b ∈ S := orbit_mem.mpr hr
  have only (i) (hi : i ∈ C) (hm : i ∈ S) : i = x ∨ i = b :=
    h.only cx cb u.ne hr hi (orbit_mem.mp hm)
  have hp : p ∉ S := fun hm => (only p h.pc hm).elim u.cut.ne u.keep.ne
  have ha : a ∉ S := fun hm => (only a h.ac hm).elim (h.not_a u.cut).symm (h.not_a u.keep).symm
  have he (i) (hi : i ∈ S) (j) (hj : j ∈ Sᶜ) (hij : G.Adj i j) : F.Adj i j := by
    by_contra hh
    exact mem_compl.mp hj (orbit_mem.mpr ((orbit_mem.mp hi).trans
      (show (G \ F).Adj i j from ⟨hij,hh⟩).reachable))
  have row (i) (hi : i ∈ S) (ci : i ∈ C) (j) (hj : j ∈ S) (hij : F.Adj i j) :
      ∑ k ∈ Sᶜ, m G i k ≤ 1 := by
    have ht : Sᶜ.filter (G.Adj i) ⊆ (neigh F i).erase j := by
      intro k hk
      obtain ⟨hk,he'⟩ := mem_filter.mp hk
      exact mem_erase.mpr ⟨(ne_of_mem_of_not_mem hj (mem_compl.mp hk)).symm,
        mem_neigh.mpr (he _ hi _ hk he')⟩
    have hl := card_le_card ht
    rw [card_filter,card_erase_of_mem (mem_neigh.mpr hij),h.two _ ci] at hl
    exact hl
  have h₃ := h.third S hp ha _ hx (h.all _ cx)
  suffices d G S ≤ 2 by omega
  have hs : ({x,b} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hb)
  rw [Shore.d,cut,← sum_subset hs]
  · have tri := h.triangle u hn
    rw [sum_pair u.ne]
    exact Nat.add_le_add (row x hx cx b hb tri) (row b hb cb x hx tri.symm)
  intro i hi hh
  apply sum_eq_zero
  intro j hj
  exact ite_eq_right fun e => hh (by simpa using only _ (h.red _ _ (he _ hi _ hj e)) hi)

lemma paired (hn : ¬ Strict G p a) (u : Pick F p x b) (v : Pick F a y c) :
    (G \ F).Reachable x y ∨ (G \ F).Reachable x c := by
  have cx := h.red _ _ u.cut.symm
  obtain ⟨i,hi,hix,hr⟩ := h.partner cx
  have hx : ¬ (G \ F).Reachable p x := fun hh =>
    (h.only h.pc h.ac h.distinct (h.matched hn) cx hh).elim u.cut.ne.symm (h.not_a u.cut)
  rcases h.cover i hi with hr'|hr'
  · rcases h.three u hn hr' with rfl|rfl|rfl
    · exact (hx hr.symm).elim
    · exact (hix rfl).elim
    exact (h.isolated hn u hr).elim
  rcases h.rev.three v (fun hh => hn (Marked.switch hh)) hr' with rfl|rfl|rfl
  · exact (hx ((h.matched hn).trans hr.symm)).elim
  · exact Or.inl hr
  exact Or.inr hr

lemma order (hn : ¬ Strict G p a) (u : Pick F p x b) :
    ∃ y c, Pick F a y c ∧ (G \ F).Reachable x y ∧ (G \ F).Reachable b c := by
  obtain ⟨y,c,v,_⟩ := h.rev.choose
  have h₁ := h.paired hn u v
  have h₂ := h.paired hn u.swap v
  rcases h₁ with h₁|h₁
  · exact ⟨y,c,v,h₁,h₂.resolve_left (fun e => h.isolated hn u (h₁.trans e.symm))⟩
  exact ⟨c,y,v.swap,h₁,h₂.resolve_right (fun e => h.isolated hn u (h₁.trans e.symm))⟩

theorem strict : Strict G p a := by
  by_contra hn
  obtain ⟨x,b,u,_⟩ := h.choose
  obtain ⟨y,c,v,hxy,hbc⟩ := h.order hn u
  have hpa := h.matched hn
  have h₁ := h.diff u.cut v.cut
  have h₂ := h.diff u.keep v.keep
  have cx := h.red _ _ u.cut.symm
  have cb := h.red _ _ u.keep.symm
  have cy := h.red _ _ v.cut.symm
  have cc := h.red _ _ v.keep.symm
  obtain ⟨P,hP,sP⟩ := h.walk h.pc h.ac h.distinct hpa
  obtain ⟨Q,hQ,sQ⟩ := h.walk cx cy h₁ hxy
  obtain ⟨R,hR,sR⟩ := h.walk cb cc h₂ hbc
  have hframe : Prism.Frame P Q R := by
    refine ⟨h.host u.cut,h.host u.keep,h.host (h.triangle u hn),h.host v.cut,h.host v.keep,
      h.host (h.rev.triangle v (fun hh => hn (Marked.switch hh))),h.distinct,h₁,h₂,?_⟩
    intro i
    rw [sP,sQ,sR]
    obtain ⟨j,hj,hr⟩ := h.touches i
    rcases h.cover _ hj with he|he
    · rcases h.three u hn he with rfl|rfl|rfl
      · exact Or.inl hr.symm
      · exact Or.inr (Or.inl hr.symm)
      exact Or.inr (Or.inr hr.symm)
    rcases h.rev.three v (fun hh => hn (Marked.switch hh)) he with rfl|rfl|rfl
    · exact Or.inl (hpa.trans hr.symm)
    · exact Or.inr (Or.inl (hxy.trans hr.symm))
    exact Or.inr (Or.inr (hbc.trans hr.symm))
  have no (i) (hi : i ∈ C) (he : F.Adj p i) : ¬ (G \ F).Reachable p i :=
    fun hr => (h.only h.pc h.ac h.distinct hpa hi hr).elim he.ne.symm (h.not_a he)
  have nd : (P.support ++ Q.support ++ R.support).Nodup := by
    rw [List.nodup_append,List.nodup_append]
    refine ⟨⟨hP,hQ,?_⟩,hR,?_⟩
    · intro i hi j hj e
      subst j
      exact no _ cx u.cut (((sP _).mp hi).trans ((sQ _).mp hj).symm)
    intro i hi j hj e
    subst j
    rcases List.mem_append.mp hi with hi|hi
    · exact no _ cb u.keep (((sP _).mp hi).trans ((sR _).mp hj).symm)
    exact h.isolated hn u (((sQ _).mp hi).trans ((sR _).mp hj).symm)
  obtain ⟨m,n,hm,ho,hcost⟩ := Prism.strict hframe nd
  exact hn ⟨m,n,hm,ho,by linarith⟩

end Gap.Adaptive.TwoRings
