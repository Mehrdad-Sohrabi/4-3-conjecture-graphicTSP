import Gap.JoinTriple

/-! # The split preserves activity away from the paired site -/
noncomputable section
namespace Gap.Source
open Finset Accounts Labelled Circle.Stem
open scoped Classical
variable {X D V : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {L : Exterior X V D} {p q c : V} {T : Finset D}

omit [Fintype D] in
lemma collected_iff (hne : c ≠ p) (hp : ∀ d ∈ T, L.site d = p)
    (hs : Safe L.a L.b L.z (picked T)) :
    (collected L p T hs).Effective c ↔ L.Effective c := by
  refine ⟨?_,fun h => collected_effective h hne hp hs⟩
  rintro ⟨_|e,d,x,y,he,hd,ht,hu,ho⟩
  · exact (hne he.symm).elim
  change L.site e = c at he
  have hn : e ∉ T := fun h => hne (he.symm.trans (hp e h))
  cases x with
  | none => simp [collected,Touch,start,stop,move,picked,hn] at ht
  | some x =>
    have hj : Touch L.a L.b L.z e x := by
      simpa [collected,Touch,start,stop,move,picked,hn] using ht
    by_contra hc
    have hbad (f u) (h : Touch L.a L.b L.z f u) (hv : L.site f ≠ c) :
        ¬ Outside L.a L.b L.z x u :=
      fun h' => hc ⟨e,f,x,u,he,hv,hj,h,h'⟩
    let S := univ.filter fun u : Option X => u.elim False (Outside L.a L.b L.z x)
    have hm (u) : some u ∈ S ↔ Outside L.a L.b L.z x u := by simp [S]
    have h₀ : none ∉ S := by simp [S]
    have hx : some x ∈ S := (hm x).mpr (fun _ _ => Iff.rfl)
    have hy : y ∈ S := by
      refine (ho S ?_).mp hx
      rintro (_|f) ha hb
      · exact False.elim (hb rfl)
      have hv := L.loopless f
      simp only [collected,start,stop,move,picked,decide_eq_true_eq] at ha hb ⊢
      by_cases h : L.a f = L.z
      · have hh : f ∈ T := by grind
        have hn' := hbad f (L.b f) (.inl ⟨h,rfl⟩) (by rw [hp f hh];exact hne.symm)
        have h' : L.b f ≠ L.z := by grind
        simp [h,hh,h',h₀,hm,hn']
      by_cases h' : L.b f = L.z
      · have hh : f ∈ T := by grind
        have hn' := hbad f (L.a f) (.inr ⟨h',rfl⟩) (by rw [hp f hh];exact hne.symm)
        simp [h,hh,h',h₀,hm,hn']
      simp only [h,h',false_and,ite_false,hm]
      exact ⟨fun hh A hA => (hh A hA).trans (hA f h h'),
        fun hh A hA => (hh A hA).trans (hA f h h').symm⟩
    cases y with
    | none => exact h₀ hy
    | some y =>
      cases d with
      | none => simp [collected,Touch,start,stop] at hu
      | some d =>
        apply hbad d y _ hd ((hm y).mp hy)
        simp only [collected,Touch,start,stop,move] at hu
        unfold Touch
        grind

end Gap.Source
