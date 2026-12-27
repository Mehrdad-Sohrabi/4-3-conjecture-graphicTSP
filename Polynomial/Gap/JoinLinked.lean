import Gap.JoinEffective

/-! # The two exits after grouping have a route outside the member -/
noncomputable section
namespace Gap.Source
open Finset Accounts Labelled Circle.Stem
open scoped Classical
variable {X D V : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {L : Exterior X V D} {p q c : V} {T : Finset D}

lemma group_links {e f u v} (h : Touch L.a L.b L.z e u) (h' : Touch L.a L.b L.z f v)
    (ho : Outside L.a L.b L.z u v) (he : e ∈ T) (hf : f ∉ T) (hq : L.site f = q)
    (hs : Safe L.a L.b L.z (picked T)) (p : V) :
    let K := collected L p T hs
    K.Linked p q ∧ Exit K p none ∧ Exit K q (some f) := by
  let K := collected L p T hs
  have hm : Touch K.a K.b K.z (some f) (some v) := by
    simpa [K,collected,start,stop,move,picked,hf,Touch] using h'
  refine ⟨⟨none,some f,none,some v,rfl,hq,.inr ⟨rfl,rfl⟩,hm,?_⟩,
    ⟨mem_filter.mpr ⟨mem_univ _,.inr rfl⟩,rfl⟩,
    ⟨mem_filter.mpr ⟨mem_univ _,hm.imp And.left And.left⟩,hq⟩⟩
  intro S hS
  have h₁ : some u ∈ S ↔ some v ∈ S := by
    let A := univ.filter fun z => some z ∈ S
    have hx (z) : z ∈ A ↔ some z ∈ S := by simp [A]
    rw [← hx,← hx]
    apply ho
    intro d ha hb
    rw [hx,hx]
    simpa [collected,start,stop,move,ha,hb] using hS (some d)
      (by simp [collected,start,move,ha]) (by simp [collected,stop,move,hb])
  refine Iff.trans ?_ h₁
  have h₂ := hS (some e)
  have hn := L.loopless e
  simp only [collected,start,stop,move,picked,he,decide_true,and_true] at h₂
  unfold Touch at h
  grind

end Gap.Source
