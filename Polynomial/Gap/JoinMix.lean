import Gap.JoinPatch

/-! # Simultaneous cyclic pivots and arbitrary changes of the internal graphs -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

variable (L : ∀ k, Option (X.Pivot k))
    (P : Member M → V → Finset X.Wire)

namespace Batch

theorem mix (hc : Subcubic M) (hp : ∀ k, L k = none → Bundle (P k) X.a X.b)
    {root : Member M → Finset V} {cost : Member M → ℝ} (T : Finset (Member M))
    (hr : ∀ k ∈ T, X.ReadyFare k (root k) (cost k)) (hn : ∀ k ∈ T, L k = none) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → X.Wire → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i v, Even (Source.chosen X.a X.b (B i) v)) ∧
      (∀ k ∉ T, SiteLaw X.a X.b (fiber k) p B) ∧
      (∀ k ∉ T, L k = none → Equipped (P k) (fiber k) p B) ∧
      (∀ k ∉ T, L k ≠ none → ∀ i, ∃ e ∈ X.outs k, B i e = true) ∧
      ∀ k ∈ T, X.Fare k (root k) (cost k) I p (fun i d => B i (.inr d)) := by
  let H : Hybrid X := ⟨T,source L,fun v => requests L P (part M v) v,valid L,register L P hc hp⟩
  obtain ⟨I,inst,p,B,hw,hs,h₀,h₁,h₂,h₃⟩ := H.patch root cost hr
    (fun k hk => unchanged L (hn _ hk))
  have hh (k) (hk : k ∉ T) : Equipped (requests L P k) (fiber k) p B := by
    constructor
    · intro i v hv
      have he : H.P v = requests L P k v := by simp [H,mem_fiber.mp hv]
      rw [← he]
      exact (h₂ k hk).1 i v hv
    intro v hv
    have he : H.P v = requests L P k v := by simp [H,mem_fiber.mp hv]
    rw [← he]
    exact (h₂ k hk).2 v hv
  have ex (k) : ∃ F : I → X.Wire → Bool, (∀ e, X.a e ∈ fiber k → k ∉ T →
      Circle.Marginal p (fun i => F i e) (2/3)) ∧
      (∀ i v, v ∈ fiber k → (Even (marks X.a X.b (fiber k) (F i) v) ↔
        Even (Redirect.across X X.a v (B i)))) ∧ (L k = none → F = B) := by
    by_cases hk : k ∈ T
    · refine ⟨B,fun _ _ h => (h hk).elim,?_,fun _ => rfl⟩
      intro i v hv
      have hf := (valid L).still hv (unchanged L (hn k hk))
      rw [(valid L).balance hv (h₀ i v),Redirect.across_still hf]
    have hl : SiteLaw (source L) X.b (fiber k) p B :=
      ⟨fun i => (hw i).le,hs,h₀,fun e he => h₁ e
        (by rw [← (valid L).same e,mem_fiber.mp he];exact hk)⟩
    obtain ⟨F,hm,he,hf⟩ := local_bits L P hc hl (hh k hk)
    exact ⟨F,fun e h _ => hm e h,he,hf⟩
  choose F hm he hf using ex
  refine ⟨I,inst,p,restore (X:=X) B F,fun i => (hw i).le,hs,even_restore he,?_,?_,?_,?_⟩
  · intro k hk
    refine ⟨fun i => (hw i).le,hs,even_restore he,?_⟩
    intro e he'
    have hne : part M (X.a e) ∉ T := by rwa [mem_fiber.mp he']
    by_cases h : part M (X.a e) = part M (X.b e)
    · simpa only [restore,ite_eq_left h] using (show (∑ i, if F (part M (X.a e)) i e then p i else 0) = 2 / 3 from hm _ e (mem_fiber.mpr rfl) hne)
    simpa only [restore,ite_eq_right h] using h₁ e hne
  · intro k hk hl
    have ht := hh k hk
    rw [requests,hl] at ht
    change Equipped (P k) (fiber k) p B at ht
    constructor
    · intro i v hv hv'
      obtain ⟨e,he,he'⟩ := ht.1 i v hv hv'
      exact ⟨e,he,(still_bit L hf hl hv ((hp _ hl v ⟨_,he⟩).1 he) i).trans he'⟩
    intro v hv hv'
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) (ht.2 v hv hv')
    have hfl : flag (P k v) (restore (X:=X) B F i) = flag (P k v) (B i) := by
      unfold flag
      have hz : (P k v).filter (fun e => restore (X:=X) B F i e) =
          (P k v).filter (fun e => B i e) := by
        apply filter_congr
        intro e he
        rw [still_bit L hf hl hv ((hp _ hl v hv').1 he) i]
      rw [hz]
    rw [hfl]
  · intro k hk hl i
    obtain ⟨l,hl⟩ := Option.ne_none_iff_exists'.mp hl
    have ht := (hh k hk).1 i _ l.left
    have hx : requests L P k (X.a l.e) = X.outs k := by
      rw [requests,hl]
      exact ite_eq_left rfl
    rw [hx] at ht
    obtain ⟨e,he,he'⟩ := ht l.size
    have hne : part M (X.a e) ≠ part M (X.b e) := by
      obtain ⟨_,ha,hb⟩ := mem_filter.mp he
      exact fun h => hb (mem_fiber.mpr (h.symm.trans (mem_fiber.mp ha)))
    exact ⟨_,he,by rw [restore,ite_eq_right hne,he']⟩
  
  intro k hk
  have eq (i : I) (d : ↥X.labels) : restore (X:=X) B F i (.inr d) = B i (.inr d) := by
    have hn : part M (X.start d) ≠ part M (X.stop d) := by
      have h := X.part_step d
      have hne : X.firstEnd d ≠ X.lastEnd d := Contraction.loopless d.val
      grind
    exact ite_eq_right hn
  simp only [eq]
  exact h₃ k hk

end Batch
end Gap.Ear.Wiring
