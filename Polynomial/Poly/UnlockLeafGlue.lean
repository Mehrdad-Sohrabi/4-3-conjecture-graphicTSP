import Poly.UnlockPhysical
import Poly.UnlockPrepare

/-! # Reinserting a strict leaf while preserving two physical terminals -/
namespace Poly.Unlock.Bud
open GraphicTSP Finset Gap Gap.Shore Gap.Slots Gap.Source Gap.Source.Leaf Gap.Replacement Gap.Blocks
open Poly.Unlock.Seam Poly.Block Poly.Trim Poly.Repair
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r a c x : V} {Y : Finset V} (h : Leaf G r c x Y)
    {M : ↥Yᶜ → ↥Yᶜ → ℕ} {N : ↥(insert r Y) → ↥(insert r Y) → ℕ} {k : ℕ}

lemma parity (hk : k ≤ 2) (hn : State (part G (insert r Y)) (port r Y) h.tip N k)
    (i : ↥Yᶜ) :
    Odd (Gap.deg (glue M N c x k) i.val) ↔ Odd (Gap.deg (link M h.top h.start k) i) := by
  have hp := h.inside_parity hk hn i.val
  have hr : i = h.top ↔ i.val = r := Subtype.ext_iff
  have hc : i = h.start ↔ i.val = c := Subtype.ext_iff
  rw [degree_glue,link_deg,deg_extend,dite_eq_left i.property,Nat.odd_iff,Nat.odd_iff]
  simp only [hr,hc,Subtype.coe_eta]
  rw [Nat.even_iff] at hp
  omega

lemma inside_even (hk : k ≤ 2) (hn : State (part G (insert r Y)) (port r Y) h.tip N k)
    {i : V} (hi : i ∈ Y) : Even (Gap.deg (glue M N c x k) i) := by
  have hp := h.inside_parity hk hn i
  rw [degree_glue,deg_extend,dite_eq_right (mt mem_compl.mp (not_not.mpr hi))]
  simp only [ne_of_mem_of_not_mem hi h.before,ne_of_mem_of_not_mem hi h.endpt,ite_false,zero_add,add_zero] at hp ⊢
  exact hp

lemma solid (hm : Outer (part G Yᶜ) h.top h.start M k) :
    Physical h.outside (link M h.top h.start k) := by
  refine ⟨(Adjacent.sym_iff _ _ _ _).mpr hm.symm,?_,hm.conn⟩
  exact (Adjacent.supp_iff _ h.virtual _).mpr (fun i j hi => hm.supp i j (fun he => hi (.inl he)))

lemma reseat (hm : Outer (part G Yᶜ) h.top h.start M k)
    (hn : State (part G (insert r Y)) (port r Y) h.tip N k) :
    Physical G (glue M N c x k) :=
  h.physical (solid h hm) (hm.supp _ _ h.missing) hn.physical

theorem closed (hm : Outer (part G Yᶜ) h.top h.start M k)
    (hn : State (part G (insert r Y)) (port r Y) h.tip N k)
    (he : ∀ i, Even (Gap.deg (link M h.top h.start k) i)) :
    Tour G (glue M N c x k) := by
  have hp := reseat h hm hn
  refine ⟨hp.symm,hp.supp,?_,hp.conn⟩
  intro i
  by_cases hi : i ∈ Y
  · exact inside_even h hm.cap hn hi
  exact Nat.not_odd_iff_even.mp <| mt (parity h hm.cap hn ⟨i,mem_compl.mpr hi⟩).mp
    (Nat.not_odd_iff_even.mpr (he _))

theorem opened (ha : a ∉ Y) (hm : Outer (part G Yᶜ) h.top h.start M k)
    (hn : State (part G (insert r Y)) (port r Y) h.tip N k)
    (he : ∀ i, Odd (Gap.deg (link M h.top h.start k) i) ↔ i = h.top ∨ i.val = a) :
    OpenTour G r a (glue M N c x k) := by
  have hp := reseat h hm hn
  refine ⟨hp.symm,hp.supp,?_,hp.conn⟩
  intro i
  by_cases hi : i ∈ Y
  · simp only [iff_false_intro (Nat.not_odd_iff_even.mpr (inside_even (M:=M) h hm.cap hn hi)),
      ne_of_mem_of_not_mem hi h.endpt,ne_of_mem_of_not_mem hi ha,or_self]
  let j : ↥Yᶜ := ⟨i,mem_compl.mpr hi⟩
  exact (parity h hm.cap hn j).trans ((he _).trans (or_congr Subtype.ext_iff Iff.rfl))

end Poly.Unlock.Bud
