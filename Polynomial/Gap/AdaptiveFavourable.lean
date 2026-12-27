import Gap.AdaptiveFlexible
import Gap.Coupling

/-! # A law and adaptive turn choices with small expected fees -/
noncomputable section
namespace Gap.Adaptive.Flexible
open Finset GraphicTSP GraphicTSP.Matching Labelled Peripheral Terminal
open scoped Classical
variable {V E X Y I : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {J : MGraph} {φ : E → J.Edge} {z c : ℕ} {b : J.Edge} {C : X → Turn J} {D : Y → Turn J}
    {S T : Finset ℕ} {t : V} [Fintype I] {p : I → ℝ} {B : I → J.Edge → Bool}

def Favourable (C : X → Turn J) (D : Y → Turn J) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → J.Edge → Bool) (x : I → X) (y : I → Y),
    Law J p B ∧ (∑ i, p i * (fee (B i) (C (x i)).spare + fee (B i) (D (y i)).spare)) < 1/2

lemma cost (h : Law J p B) (f : J.Edge) : (∑ i, p i * fee (B i) f) = 1/3 := by
  have he : (∑ i, p i * fee (B i) f) + (∑ i, if B i f then p i else 0) = ∑ i, p i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases hi : B i f <;> simp [fee,hi]
  rw [h.total,h.marginals] at he
  linarith

theorem favourable_mixed (h : Primitive J) {M : J.Edge → Prop}
    (hM : IsPerfectMatching J M) (hC : Mixed C M) (hD : Mixed D M) :
    Favourable C D := by
  obtain ⟨I,inst,p,B,k,hp,hs,hb,hm,hk,he⟩ := prescribed_mass h hM
  have law : Law J p B := ⟨hp,hs,hb,hm⟩
  obtain ⟨⟨u,hu⟩,⟨u',hu'⟩⟩ := hC
  obtain ⟨⟨v,hv⟩,⟨v',hv'⟩⟩ := hD
  let x (i) := if i = k then u' else u
  let y (i) := if i = k then v' else v
  refine ⟨I,inst,p,B,x,y,law,?_⟩
  have point (i) : p i * (fee (B i) (C (x i)).spare + fee (B i) (D (y i)).spare) =
      p i * fee (B i) (C u).spare + p i * fee (B i) (D v).spare -
        (if i = k then 2 * p k else 0) := by
    by_cases hi : i = k
    · subst i
      have hu'' : B k (C u').spare = true := by simpa using mt (he _).mp hu'
      have hv'' : B k (D v').spare = true := by simpa using mt (he _).mp hv'
      simp [x,y,fee,(he _).mpr hu,(he _).mpr hv,hu'',hv'']
      ring
    simp [x,y,hi,mul_add]
  rw [sum_congr rfl (fun i _ => point i),sum_sub_distrib,sum_add_distrib,cost law,cost law]
  norm_num [hk]

theorem favourable_source (h : Primitive J) (_u : X) (v : Y)
    (hc : ∀ M, IsPerfectMatching J M → ∃ x, ¬ M (C x).spare) : Favourable C D := by
  obtain ⟨I,inst,p,B,hl⟩ := h.law
  choose x hx using fun i => hc _ (hl.perfect i)
  refine ⟨I,inst,p,B,x,fun _ => v,hl,?_⟩
  have hh (i) : fee (B i) (C (x i)).spare = 0 := by
    have : B i (C (x i)).spare = true := by simpa using hx i
    simp [fee,this]
  simp only [hh,zero_add,cost hl]
  norm_num

theorem saving (A : Variations G t J φ X Y) (h : Favourable A.C A.D) : Saving A := by
  obtain ⟨I,inst,p,B,x,y,hl,hf⟩ := h
  obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i, p i) ≠ 0 by rw [hl.total];norm_num)
  let u := x i
  let v := y i
  have point (k) : p k * (3 * (A.orient (x k) (y k)).size φ (B k)) =
      p k * (3 * (A.orient u v).size φ (B k)) +
      6 * (p k * (fee (B k) (A.C (x k)).spare + fee (B k) (A.D (y k)).spare)) -
      6 * (p k * fee (B k) (A.C u).spare) - 6 * (p k * fee (B k) (A.D v).spare) := by
    rw [A.size_eq _ (hl.perfect k),A.size_eq _ (hl.perfect k)]
    ring
  refine ⟨I,inst,p,B,x,y,hl,?_⟩
  rw [sum_congr rfl (fun i _ => point i),sum_sub_distrib,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,cost hl,cost hl,(A.orient u v).mean p B hl.total hl.marginals]
  linarith

theorem adaptive (h : Primitive J) (hs : SimpleStars J)
    (hc : ThreeConnected J) (hb : Joins b z c) :
    ∃ S T, ∃ (_A : Zones J b z c S T) (_P : Plan J z c S T) (K : Choices J z c S T),
      Favourable (fun x => (K.C x).toTurn) (fun y => (K.D y).toTurn) := by
  obtain ⟨S,H,hcS⟩ := source h hs hc hb
  by_cases ht : ∃ T, Disjoint S T ∧ c ∈ T ∧ InducedRim J T
  · obtain ⟨U,hd,hu,hU⟩ := ht
    obtain ⟨T,sep,H'⟩ := sink h hs hc hb H hd hu hU
    let A : Zones J b z c S T := ⟨h,hs,hc,hb,H,Or.inl H',sep⟩
    obtain ⟨P⟩ := A.plan
    obtain ⟨K⟩ := A.choices
    have cyc : CyclePair (fun x => (K.C x).toTurn) (fun y => (K.D y).toTurn) b :=
      ⟨S,T,sep,H.induced,H'.induced,InducedRim.cross hb A.src_mem A.t_out,
      InducedRim.cross (Or.symm hb) A.dst_mem A.s_out,A.cover_src K,A.cover_dst K H'.induced⟩
    obtain ⟨M,hM,hm,hm'⟩ := cyc.matching h hs
    exact ⟨S,T,A,P,K,favourable_mixed h hM hm hm'⟩
  · let A : Zones J b z c S {c} := ⟨h,hs,hc,hb,H,Or.inr rfl,by simpa using hcS⟩
    obtain ⟨P⟩ := A.plan
    obtain ⟨K⟩ := A.choices
    obtain ⟨u,hu,f,_,_,hf⟩ := H.induced.follow H.contains b
    let x : Meet S z := ⟨u,mem_erase.mpr ⟨(Obstruction.vertices h.wf hf).2.2.symm,hu⟩⟩
    let y : Fork {c} c := ⟨c,mem_singleton_self _,Or.inr rfl⟩
    exact ⟨S,{c},A,P,K,favourable_source h x y
      ((H.induced.alternative (A.cover_src K) h hs hb H.contains hcS).resolve_right ht)⟩

end Gap.Adaptive.Flexible
