import Poly.DualRunCollapse

/-! # Reading the contraction of the two nominated outlet sites -/
namespace Poly.Layout.Mandate.Two
open Trim Gap GraphicTSP Finset Gap.Source
open Poly.Weave
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {I : V → ℕ}
    {H : SimpleGraph V} {p a c : V} {G : MGraph} {s : List ℕ}

structure Ranks (H : SimpleGraph V) (p a c : V) (f : V → ℕ) : Prop where
  first : f p = 0
  second : f a = 1
  raised : ∀ x, Inner p a x → 2 ≤ f x
  inj : Function.Injective f
  lower : ∀ x, Inner p a x → ∃ y, H.Adj x y ∧ f y < f x
  higher : ∀ x, x ≠ c → Inner p a x → ∃ y, H.Adj x y ∧ f x < f y

theorem numbered (D : Read I s (adjacency G) H) (hlt : ∀ x, I x < G.verts.length)
    (h : Region H p a) (hc : Inner p a c) :
    Ranks H p a c (fun x => weight G s (I p,I a,I c) (I x)) := by
  let J := code I p a
  let T : Bipolar.Task := ((splice G.verts.length (adjacency G) s (I p) (I a),I p,I c),
    s.map (redirect (I p) (I a)))
  have hF : Bipolar.Fits J (contracted H p a) none (q p a c) T :=
    ⟨splice_read D hlt p a,rfl,by simp [J,T,q,hc,code],(q_ne hc).symm,h.quotient,connected h⟩
  let f := fun x => weight G s (I p,I a,I c) (I x)
  let g := fun x => Bipolar.rank T (J x)
  have hz : g none = 0 := (hF.zero _).mpr rfl
  have ht : f p = 0 := by simp [f,weight]
  have hu : f a = 1 := by simp [f,weight,D.inj.eq_iff,h.distinct.symm]
  have he (x) (hx : Inner p a x) : f x = 2 + g (q p a x) := by
    simp [f,weight,D.inj.eq_iff,hx.1,hx.2,g,J,q,hx,code,T]
  have hh (x) (hx : Inner p a x) : 2 ≤ f x := by rw [he x hx];omega
  have low (y) (hy : ¬ Inner p a y) : f y ≤ 1 := by
    unfold Source.Inner at hy
    rcases or_iff_not_imp_left.mpr (show ¬ y = p → y = a from
      fun hn => by_contra fun hm => hy ⟨hn,hm⟩) with rfl|rfl <;> omega
  refine ⟨ht,hu,hh,?_,?_,?_⟩
  · intro x y hxy
    change f x = f y at hxy
    by_cases hx : Inner p a x
    · by_cases hy : Inner p a y
      · rw [he _ hx,he _ hy] at hxy
        exact q_unique hx (hF.inj (Nat.add_left_cancel hxy))
      have := hh x hx
      have := low y hy
      omega
    by_cases hy : Inner p a y
    · have := hh y hy
      have := low x hx
      omega
    unfold Source.Inner at hx hy
    grind
  · intro x hx
    obtain ⟨_,⟨_,u,y,huv,heq,rfl⟩,hr⟩ := hF.previous (q_ne hx)
    refine ⟨y,(q_unique hx heq.symm).symm ▸ huv,?_⟩
    change f y < f x
    by_cases hy : Inner p a y
    · rw [he _ hx,he _ hy]
      exact Nat.add_lt_add_left hr _
    have := low y hy
    have := hh x hx
    omega
  intro x hxc hx
  obtain ⟨_,⟨_,u,y,huv,heq,rfl⟩,hr⟩ := hF.following
    (show q p a x ≠ q p a c from fun e => hxc (q_unique hx e))
  refine ⟨y,(q_unique hx heq.symm).symm ▸ huv,?_⟩
  change g (q p a x) < g (q p a y) at hr
  have hy : Inner p a y := by
    by_contra hy
    rw [q_none.mpr hy,hz] at hr
    omega
  change f x < f y
  rw [he _ hx,he _ hy]
  exact Nat.add_lt_add_left hr _

end Poly.Layout.Mandate.Two
