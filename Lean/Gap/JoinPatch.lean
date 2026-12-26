import Gap.JoinCollect
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly _root_.Gap.Collapse
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M}

namespace Hybrid
variable (H : Hybrid X)

open Source

theorem patch (root : Member M → Finset V) (cost : Member M → ℝ)
    (hr : ∀ k ∈ H.T, X.ReadyFare k (root k) (cost k))
    (ha : ∀ k ∈ H.T, ∀ e ∈ X.outs k, H.A e = X.a e) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (B : I → X.Wire → Bool),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i v, Even (chosen H.A X.b (B i) v)) ∧
      (∀ e, part M (X.a e) ∉ H.T → (∑ i, if B i e then w i else 0) = 2/3) ∧
      (∀ k ∉ H.T, Equipped H.P (fiber k) w B) ∧
      ∀ k ∈ H.T, X.Fare k (root k) (cost k) I w (fun i d => B i (.inr d)) := by
  obtain ⟨I,f,w,C,hw,hs,he,hm,hp,hf⟩ := H.collect root cost hr
  have ex (k) : ∃ D : I → X.Wire → Bool, (∀ i d, D i (.inr d) = C i (.inr d)) ∧
      (k ∉ H.T → D = C) ∧ ∀ i v, v ∈ fiber k → Even (chosen H.A X.b (D i) v) := by
    by_cases hk : k ∈ H.T
    · obtain ⟨D,_,hl,hd,_⟩ := hf _ hk
      refine ⟨D,hl,fun hn => (hn hk).elim,?_⟩
      intro i v hv
      have h := H.dir.still hv (ha _ hk)
      simpa only [chosen,inc,h] using hd i v hv
    exact ⟨C,fun _ _ => rfl,fun _ => rfl,fun i v hv => he i v (by rwa [mem_fiber.mp hv])⟩
  choose D hl hd hh using ex
  let B := X.unionBits D
  have agree (i) (d) : B i (.inr d) = C i (.inr d) := hl _ i d
  have eq {k} (v) (hv : v ∈ fiber k) (i) (e) (h : e ∈ inc H.A X.b v) : B i e = D k i e := by
    rcases e with e|d
    · have h' := (mem_filter.mp h).2
      rw [H.dir.inner] at h'
      exact X.union_equal (C:=fun i d => C i (.inr d)) hl hv h' i
    rw [agree,hl]
  have fixed {k} (v) (hv : v ∈ fiber k) (hk : k ∉ H.T) (i) (e) (h : e ∈ inc H.A X.b v) :
      B i e = C i e := by rw [eq _ hv _ _ h,hd _ hk]

  refine ⟨I,f,w,B,hw,hs,?_,?_,?_,?_⟩
  · intro i v
    have hv : v ∈ fiber (part M v) := mem_fiber.mpr rfl
    have h : (inc H.A X.b v).filter (fun e => B i e) =
        (inc H.A X.b v).filter (fun e => D (part M v) i e) := by
      exact filter_congr fun e he => by rw [eq _ hv _ _ he]
    rw [chosen,h]
    exact hh _ i v hv
  · intro e hn
    have h : ∀ i, B i e = C i e := by intro i;unfold B unionBits;rw [hd _ hn]
    simpa only [h] using hm e hn
  · intro k hk
    constructor
    · intro i v hv hv'
      obtain ⟨e,he,he'⟩ := (hp k hk).1 i v hv hv'
      exact ⟨e,he,(fixed _ hv hk _ _ ((H.safe v ⟨_,he⟩).1 he)).trans he'⟩
    intro v hv hn
    refine Eq.trans ?_ ((hp k hk).2 v hv hn)
    apply sum_congr rfl
    intro i _
    have hh : (H.P v).filter (fun e => B i e) = (H.P v).filter (fun e => C i e) :=
      filter_congr fun e he => by rw [fixed _ hv hk _ _ ((H.safe v hn).1 he)]
    rw [flag,flag,hh]
  intro k hk
  simp only [agree]
  exact hf _ hk

end Hybrid
end Gap.Ear.Wiring

