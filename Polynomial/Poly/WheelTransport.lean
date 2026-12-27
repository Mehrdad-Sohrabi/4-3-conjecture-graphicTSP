import Poly.WheelSide

namespace Poly.WheelTransport
open Gap Gap.Circle Gap.Ear Gap.Contraction Finset
open scoped Classical
variable {n : ℕ} {p a : Fin n}

variable {G : SimpleGraph (Fin n)} {C : Cover G} {k : C.Piece}
  {W : Wheel G k} {x y : Fin (fiber k).card}

theorem transport (W' : Wheel G k) (hne : x ≠ y) (hc : Circle.Close x y ∨ W.chord x y) :
    ∃ p' a', W'.atPos p' = W.atPos x ∧ W'.atPos a' = W.atPos y ∧
      (Circle.Close p' a' ∨ W'.chord p' a') := by
  let u := W.atPos.trans W'.atPos.symm
  have hu (i) : W'.atPos (u i) = W.atPos i := W'.atPos.apply_symm_apply _
  refine ⟨u x,u y,hu _,hu _,?_⟩
  by_contra! hn
  obtain ⟨hcl,hch⟩ := hn
  let f := fun i => u i ∈ arc (u x) (u y)
  have he := u.injective.ne hne
  have adj (i j) (hi : i ≠ x) (hj : j ≠ y) (ha : G.Adj (W.point i) (W.point j))
      (hf : f i) : f j := by
    by_contra hfj
    apply hch
    refine ⟨u i,hf,u.injective.ne hi,u j,(arc_reverse he _).mpr hfj,u.injective.ne hj,?_⟩
    simpa only [Wheel.point,hu] using ha
  have ca : Const f x y := by
    apply constant_on hne
    intro i hi hj
    exact ⟨adj _ _ (notEnds hne hi).1 (notEnds hne hj).2 (W.cycle i),
      adj _ _ (notEnds hne hj).1 (notEnds hne hi).2 (W.cycle i).symm⟩
  have cb : Const f y x := by
    apply constant_on hne.symm
    intro i hi hj
    exact ⟨adj _ _ (notEnds hne.symm hi).2 (notEnds hne.symm hj).1 (W.cycle i),
      adj _ _ (notEnds hne.symm hj).2 (notEnds hne.symm hi).1 (W.cycle i).symm⟩

  obtain ⟨i,hi,j,hj,hij⟩ := transfer_side W.large hne u f ca cb (fun _ => Iff.rfl) hcl
  rcases hc with (hc|hc)|⟨z,hz,hzx,t,ht,hty,hzt⟩
  · exact (not_le.mpr (arc_long hne u cb (fun _ => Iff.rfl) hcl hj)) hc
  · have hd : Const (fun i => ¬ f i) x y := fun i hi j hj => not_congr (ca i hi j hj)
    exact (not_le.mpr (arc_long hne.symm u hd (fun i => (arc_reverse he _).symm)
      (fun hh => hcl (Or.symm hh)) hi)) hc
  apply hij
  have hs : z ∈ segment x y := mem_erase.mpr ⟨hzx,hz⟩
  have ht' : t ∈ segment y x := mem_erase.mpr ⟨hty,ht⟩
  exact (ca i hi z hs).trans ((Iff.intro (adj _ _ hzx hty hzt)
    (adj _ _ (notEnds hne.symm ht').2 (notEnds hne hs).2 hzt.symm)).trans (cb t ht' j hj))

end Poly.WheelTransport
