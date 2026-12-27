import Poly.OuterDirectCopies

/-! # Singleton accounts and certified pair retention -/

namespace Poly.Outer.Direct
open Finset Gap Gap.Assembly Gap.Accounts Gap.Missing Gap.Labelled

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : SimpleGraph V} {a b : E → V} {R : Finset V} {rank : V → ℕ}
  {P : V → Finset E} {v : V}

/-- A root with no exits costs zero, irrespective of incoming labels. -/
theorem singleton_root (hg : ∀ e, G.Adj (a e) (b e)) (he : exits a v = ∅)
    (hr : v ∈ R) : Rule G a b {v} R rank 0 P := by
  have hn (e : E) : a e ≠ v := fun hh => by
    have h : e ∈ exits a v := mem_filter.mpr ⟨mem_univ _,hh⟩
    simp [he] at h
  have ho : Descends a b {v} rank := fun e h => (hn e (mem_singleton.mp h)).elim
  apply Rule.mono (reserved hg ho (fun _ => false) ?_)
  · simp [costOf,hn]
  intro T hs ht hd
  obtain ⟨u,hu⟩ := ht
  exact (disjoint_left.mp hd hu ((mem_singleton.mp (hs hu)).symm ▸ hr)).elim

/-- Reserve a single label and take every other label only when selected.
The first exit costs four thirds, every additional exit two thirds. -/
theorem singleton_reserve [DecidableEq E] (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b {v} rank) (hx : (exits a v).Nonempty) :
    Rule G a b {v} R rank (2 * ((exits a v).card : ℝ) + 2) P := by
  obtain ⟨d,hd⟩ := hx
  let r (e) := decide (e = d)
  apply Rule.mono (reserved hg ho r ?_)
  · have he (e) : price r e = 2 + if e = d then 2 else 0 := by
      by_cases h : e = d <;> norm_num [price,r,h]
    simp only [costOf,mem_singleton]
    change (∑ e ∈ exits a v, price r e) ≤ _
    simp [he,sum_add_distrib,hd,mul_comm]
  intro T hs ht _
  obtain ⟨u,hu⟩ := ht
  have ha : a d = v := (mem_filter.mp hd).2
  have hi : a d ∈ T := by rwa [ha,← mem_singleton.mp (hs hu)]
  exact .inl ⟨d,hi,fun h => (hg _).ne (ha.trans (mem_singleton.mp (hs h)).symm),by simp [r]⟩

/-- A pair which is hit in every row needs no reservation. Additional
exits, if any, are also free on their zero bit. -/
theorem singleton_pair (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b {v} rank) (hp : (P v).card = 2) (hs : P v ⊆ exits a v) :
    Rule G a b {v} R rank (2 * ((exits a v).card : ℝ)) P := by
  apply Rule.mono (reserved hg ho (fun _ => false) ?_)
  · simp [costOf,price,exits,mul_comm]
  intro T hsub ht _
  obtain ⟨u,hu⟩ := ht
  refine .inr ⟨v,mem_singleton_self _,hp,?_⟩
  intro e he
  have ha : a e = v := (mem_filter.mp (hs he)).2
  have hi : a e ∈ T := by rwa [ha,← mem_singleton.mp (hsub hu)]
  exact ⟨hi,fun h => (hg _).ne (ha.trans (mem_singleton.mp (hsub h)).symm)⟩

theorem singleton_two (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b {v} rank) (hp : (P v).card = 2) (he : P v = exits a v) :
    Rule G a b {v} R rank 4 P := by
  apply Rule.mono (singleton_pair hg ho hp he.le)
  rw [← he,hp]
  norm_num

end Poly.Outer.Direct
