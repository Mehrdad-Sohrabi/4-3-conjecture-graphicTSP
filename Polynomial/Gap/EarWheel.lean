import Gap.EarOrder

/-! # Actual quotient and physical endpoint coordinates -/
noncomputable section
namespace Gap.Ear
open Finset Links Contraction
open scoped Classical

variable {V : Type} [Fintype V] {M G : SimpleGraph V} {A B : Member M} {x y : V}

def host (M G : SimpleGraph V) : Ends (Member M) (Edge M G) := ⟨left,right⟩

lemma host_label (h : G.Adj x y) (hn : part M x ≠ part M y) :
    ∃ e : Edge M G, (host M G).joins e (part M x) (part M y) ∧
      (e.val = (x,y) ∨ e.val = (y,x)) := by
  obtain ⟨e,he⟩ := labelled h hn
  refine ⟨e,?_,he⟩
  rcases he with he|he <;> simp [host,left,right,Ends.joins,he]

lemma host_adj (ha : (Contraction.graph M G).Adj A B) :
    (Separation.graph (host M G)).Adj A B := by
  obtain ⟨hn,x,y,rfl,rfl,he⟩ := ha
  obtain ⟨e,hh,_⟩ := host_label he hn
  exact ⟨hn,e,hh⟩

lemma host_access (hg : G.Connected) {T : Finset (Member M)} (ht : ∃ A, A ∉ T) :
    Access (host M G) T := by
  rintro K hK ⟨A,hA⟩
  obtain ⟨B,hB⟩ := ht
  by_contra! hn
  have hr := Contraction.connected M hg A B
  apply hB
  apply hK
  clear hB
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hA
  | tail _ he ih =>
    by_contra hh
    obtain ⟨_,e,he'⟩ := host_adj he
    exact hn _ ⟨_,ih,_,hh,he'⟩

structure Wheel (G : SimpleGraph V) (A : Member M) where
  large : 4 ≤ (fiber A).card
  atPos : Fin (fiber A).card ≃ ↥(fiber A)
  cycle : ∀ i, G.Adj (atPos i).val (atPos (finRotate _ i)).val
  safe : ∀ i ∈ fiber A, ∀ j ∈ fiber A, PairSafe G i j

namespace Wheel
variable (W : Wheel G A)

abbrev point (i : Fin (fiber A).card) := (W.atPos i).val

def pos (x : V) : Fin (fiber A).card :=
  if h : x ∈ fiber A then W.atPos.symm ⟨x,h⟩ else ⟨0,by have := W.large;omega⟩

lemma owner (i) : part M (W.point i) = A := mem_fiber.mp (W.atPos i).property

lemma point_pos (hx : part M x = A) : W.point (W.pos x) = x := by
  simp only [point,pos,dite_eq_left (mem_fiber.mpr hx),Equiv.apply_symm_apply]

lemma pos_point (i) : W.pos (W.point i) = i := by
  simp only [pos,dite_eq_left (mem_fiber.mpr (W.owner i)),point,Subtype.coe_eta,Equiv.symm_apply_apply]

def port (e : Edge M G) :=
  if part M e.val.1 = A then W.pos e.val.1 else W.pos e.val.2

lemma label (h : G.Adj x y) (hx : part M x ≠ A) (hy : part M y = A) :
    ∃ e : Edge M G, (host M G).joins e (part M x) A ∧ W.port e = W.pos y := by
  obtain ⟨e,he,hs⟩ := host_label h (show part M x ≠ part M y by rwa [hy])
  rw [hy] at he
  exact ⟨e,he,by rcases hs with hs|hs <;> simp [port,hs,hx,hy]⟩

lemma two (hg : TwoConnected G) {S : Finset (Member M)} (hs : Attached (host M G) A S) :
    ∃ a b, boundary (host M G) S a ∧ boundary (host M G) S b ∧ W.port a ≠ W.port b := by
  have hn : ¬ Contraction.Plain A := by
    obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp (show 1 < (fiber A).card from
      lt_of_lt_of_le (by decide) W.large)
    exact fun h => hne (h _ _ (mem_fiber.mp hi) (mem_fiber.mp hj))
  obtain ⟨i,j,k,l,hij,hkl,hi,hk,hj,hl,hne⟩ := two_sites hg hn (S : Set (Member M))
    hs.1 hs.2.1 (fun _ ha _ he hb => hs.2.2 _ ha _ hb (host_adj he))
  obtain ⟨e,he,he'⟩ := W.label hij (ne_of_mem_of_not_mem hi hs.2.1) hj
  obtain ⟨d,hd,hd'⟩ := W.label hkl (ne_of_mem_of_not_mem hk hs.2.1) hl
  refine ⟨_,_,⟨_,hi,_,hs.2.1,he⟩,⟨_,hk,_,hs.2.1,hd⟩,?_⟩
  rw [he',hd']
  exact fun hh => hne ((W.point_pos hj).symm.trans ((congrArg W.point hh).trans (W.point_pos hl)))

def chord (p a : Fin (fiber A).card) :=
  ∃ i ∈ Circle.arc p a, i ≠ p ∧ ∃ j ∈ Circle.arc a p, j ≠ a ∧ G.Adj (W.point i) (W.point j)

def rim : Rim (host M G) A := ⟨_,W.large,W.port,W.chord⟩

end Wheel
end Gap.Ear
