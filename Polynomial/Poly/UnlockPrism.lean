import Poly.UnlockRings
/-! # Prism construction from the graph and two terminals.
The geometry proof adapts TwoRings.prism_of_tests to require the
three walks to be exactly the ones found by the bounded scans. -/
namespace Poly.Unlock
open Poly.Trim Gap Gap.Adaptive Gap.Slots Finset
variable {n : ℕ} {G F : SimpleGraph (Fin n)} {C : Finset (Fin n)}
  {A : Rows} {p a : Fin n}

theorem find_prism (ha : Codes A G) (h : TwoRings G p a C F) (hn : TwoRings.Stuck G F p a) :
    ∃ x b y c : Fin n, Good G p a (prism (A,p.val,a.val) ((x.val,b.val),y.val,c.val)) 7 := by
  obtain ⟨x,b,u,_⟩ := h.choose
  obtain ⟨y,c,v,hxy,hbc⟩ := h.orderChecked hn u
  have hpa := h.matchedChecked hn
  have h₁ := h.diff u.cut v.cut
  have h₂ := h.diff u.keep v.keep
  have cx := h.red _ _ u.cut.symm
  have cb := h.red _ _ u.keep.symm
  have cy := h.red _ _ v.cut.symm
  have cc := h.red _ _ v.keep.symm
  have hw := strip_spec ha h hn u v
  obtain ⟨P,hP,sP,wP⟩ := walk_read h hw h.pc h.ac h.distinct hpa
  obtain ⟨Q,hQ,sQ,wQ⟩ := walk_read h hw cx cy h₁ hxy
  obtain ⟨R,hR,sR,wR⟩ := walk_read h hw cb cc h₂ hbc
  have hframe : Prism.Frame P Q R := by
    refine ⟨h.host u.cut,h.host u.keep,h.host (h.triangleChecked u hn),h.host v.cut,h.host v.keep,
      h.host (h.rev.triangleChecked v hn.flip),h.distinct,h₁,h₂,?_⟩
    intro i
    rw [sP,sQ,sR]
    obtain ⟨j,hj,hr⟩ := h.touches i
    rcases h.cover _ hj with he|he
    · rcases h.threeChecked u hn he with rfl|rfl|rfl
      · exact Or.inl hr.symm
      · exact Or.inr (Or.inl hr.symm)
      exact Or.inr (Or.inr hr.symm)
    rcases h.rev.threeChecked v hn.flip he with rfl|rfl|rfl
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
    exact h.isolatedChecked hn u (((sQ _).mp hi).trans ((sR _).mp hj).symm)
  refine ⟨x,b,y,c,?_⟩
  simp only [prism,frame,wP,wQ,wR]
  rw [ha.1]
  exact render_good hframe nd

end Poly.Unlock
