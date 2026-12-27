import Poly.KernelEstimate

/-! # The actual output realizes the sharp primitive internal estimate

The orientation witnesses below are proof data. The list generator does
not compute them and does not execute any minimization over tours.
-/
namespace Poly.Kernel
open Finset GraphicTSP Gap.Adaptive Gap.Adaptive.Peripheral Gap.Adaptive.Network
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {J : MGraph} {φ : E → J.Edge} {active : J.Edge → Prop}
    {t : V} {N : Network G J active φ}

theorem internal_estimate (b : J.Edge)
    (B : Ends N t (J.ends b).1 (J.ends b).2)
    (h : Primitive J) (hs : SimpleStars J) (hc : ThreeConnected J) (hn : J.NoBridge) :
    let z := (J.ends b).1
    let c := (J.ends b).2
    let p := distribution (J,b.val)
    ∃ S T, ∃ (A : Zones J b z c S T) (P : Plan J z c S T) (K : Choices J z c S T),
      Estimate (variations B A P K) (weight p) (singles J p) := by
  let z := (J.ends b).1
  let c := (J.ends b).2
  let p := distribution (J,b.val)
  let S := (first (J,b.val)).toFinset
  let T := (second (J,b.val)).toFinset
  have hb : Joins b z c := Or.inl rfl
  obtain ⟨hl,H,hcS,ht⟩ := distribution_spec h hs hc hn b
  have ha := adapt hl
  rcases ht with ⟨_,hno⟩ | ⟨_,sep,H',hmix⟩
  · let A : Zones J b z c S {c} := ⟨h,hs,hc,hb,H,Or.inr rfl,by simpa [S,c] using hcS⟩
    obtain ⟨P⟩ := A.plan
    obtain ⟨K⟩ := A.choices
    obtain ⟨u,hu,f,_,_,hf⟩ := H.induced.follow H.contains b
    let x : Meet S z := ⟨u,mem_erase.mpr ⟨(Obstruction.vertices h.wf hf).2.2.symm,hu⟩⟩
    let y : Fork {c} c := ⟨c,mem_singleton_self _,Or.inr rfl⟩
    refine ⟨S,{c},A,P,K,Poly.Kernel.move_source _ ha x y ?_⟩
    intro i
    have huse := (H.induced.alternative (A.cover_src K) h hs hb H.contains hcS).resolve_right hno
    obtain ⟨q,hq⟩ := huse _ (ha.perfect i)
    exact ⟨q,Bool.eq_true_of_not_eq_false hq⟩
  · let A : Zones J b z c S T := ⟨h,hs,hc,hb,H,Or.inl H',sep⟩
    obtain ⟨P⟩ := A.plan
    obtain ⟨K⟩ := A.choices
    obtain ⟨i,hi,hs',ht'⟩ := strong_row_index hl hmix
    exact ⟨S,T,A,P,K,Poly.Kernel.move_after _ ha i hi
      ((A.cover_src K).mixed hs') ((A.cover_dst K H'.induced).mixed ht')⟩

end
end Poly.Kernel
