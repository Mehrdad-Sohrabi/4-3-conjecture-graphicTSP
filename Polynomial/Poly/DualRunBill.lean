import Poly.DualRunCosts

/-! # Local charge when two terminal vertices have external exits -/
namespace Poly.Layout.Mandate.Two
open Gap Gap.Source Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {S : Finset (Fin n)} {E : Type} [Fintype E] [DecidableEq E]
    {a b A B : E → Fin n} {J : SimpleGraph ↥S} {p q c x y : ↥S}
    {f : Fin n → ℕ} {U P : Finset E} {i : Fin n}

namespace Direction
variable (H : Direction a b A B S J f)
    (R : Ranks J p q c (fun v => f v.val)) (h : Region J p q)
include H R

theorem first_cost (hb : Best a b p.val (exits A p.val) P)
    (hp : (ports a b S p.val).card ≤ 2)
    (h₁ : (ports a b S p.val).card = 2 → Safe a b p.val (fun e => decide (e ∈ ports a b S p.val))) :
    units (exits A p.val) P ≤ 2 := by
  have he : exits A p.val = ports a b S p.val := by
    apply Subset.antisymm _ (H.outside p)
    intro e he
    by_contra hn
    obtain ⟨_,y,hy,_⟩ := H.inside p e he hn
    exact Nat.not_lt_zero _ (hy.trans_eq R.first)
  rw [he] at hb ⊢
  exact cap hb (fun h => h₁ (le_antisymm hp h)) 0 hp

include h in
theorem second_cost (hb : Best a b q.val (exits A q.val) P)
    (hq : (ports a b S q.val).card ≤ 1) :
    units (exits A q.val) P ≤ 2 := by
  have reduced (d) (hd : d ∈ exits A q.val) (hn : d ∉ ports a b S q.val) :
      Touch a b q.val d p.val := by
    obtain ⟨_,y,hy,ht⟩ := H.inside q d hd hn
    have he : y = p := by
      by_contra he
      have hn : y ≠ q := fun he => hy.ne (congrArg (fun i : ↥S => f i.val) he)
      have hh : 2 ≤ f y.val := R.raised y ⟨he,hn⟩
      rw [show f q.val = 1 from R.second] at hy
      omega
    exact he ▸ ht
  by_cases hs : exits A q.val ⊆ ports a b S q.val
  · exact cap hb (fun h' => by have := card_le_card hs;omega) 0 ((card_le_card hs).trans (by omega))
  obtain ⟨e,he,hne⟩ := not_subset.mp hs
  have hf : exits A q.val ⊆ insert e (ports a b S q.val) := by
    intro d hd
    by_cases hh : d ∈ ports a b S q.val
    · exact mem_insert.mpr (.inr hh)
    exact mem_insert.mpr (.inl (H.unique q p d e (reduced d hd hh) (reduced e he hne)))
  obtain ⟨v,hv,had⟩ := h.right
  have hh : f q.val < f v.val := by
    have ht : 2 ≤ f v.val := R.raised _ hv
    rw [show f q.val = 1 from R.second]
    omega
  apply cap hb _ 0
  · exact (card_le_card hf).trans ((card_insert_le _ _).trans (by omega))
  exact fun _ => proper_safe H.ne H.bypass q.property ⟨e,he,(H.inside q e he hne).1⟩
    (H.prev had hh)

include h in
theorem middle_cost (hx : Inner p q x) (hb : Best a b x.val (exits A x.val) P)
    (ho : ports a b S x.val = ∅)
    (hc : Safe a b c.val (fun e => decide (e ∈ Missing.inner a b S c.val)))
    (z : ℕ) (hz : (neigh J c).card ≤ 2 + z) :
    units (exits A x.val) P ≤ 2 + (if x.val = c.val then z else 0) := by
  have hs : exits A x.val ⊆ Missing.inner a b S x.val :=
    fun e he => (H.inside x e he (by simp [ho])).1
  obtain ⟨y,hj,hr⟩ := R.lower x hx
  obtain ⟨e,he,he',_⟩ := H.into hj hr
  by_cases heq : exits A x.val = Missing.inner a b S x.val
  · have hi : x = c := by
      by_contra hn
      obtain ⟨v,hv,h'⟩ := R.higher x hn hx
      obtain ⟨d,hd,hd'⟩ := H.prev hv h'
      exact hd' (heq.symm ▸ hd)
    subst x
    rw [heq] at hb ⊢
    rw [if_pos rfl]
    exact cap hb (fun _ => hc) z ((H.near _).trans_le hz)
  have hss := ssubset_of_subset_of_ne hs heq
  have ht := card_lt_card hss
  rw [H.near] at ht
  have ht' : (neigh J x).card ≤ 3 := h.cubic x
  exact cap hb (fun _ => proper_safe H.ne H.bypass x.property ⟨e,he,he'⟩
    (exists_of_ssubset hss)) _ (by omega)

end Direction
end Poly.Layout.Mandate.Two
