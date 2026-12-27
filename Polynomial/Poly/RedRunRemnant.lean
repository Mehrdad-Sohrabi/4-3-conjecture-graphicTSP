import Poly.RedRunBranch

/-! # The remaining obstruction and its two-terminal component -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source Gap.Lines
open scoped Classical

namespace RedPlan
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  {p c a x y q : V} {C U Y Z S : Finset V} {act : V → Prop}

variable {r : V}

theorem remnant (h : Components G p a C act) (hc : Source.Inner p a c) (he : act c)
    (hn : ¬ Run G act p a) : ∃ x r Y, Residual G p a c x r Y C act := by
  have hi : Interior G p a := of_not_not fun h' => hn (separate h hc he h')
  have hh := h.joined hi ⟨_,hc,he⟩
  have hno : ¬ Dual G act p a := fun h => hn (.inr (.inr h))
  obtain ⟨x,hx,Y,hb,ht⟩ := branch hh hno hc he
  have hquiet := inactive hh hno hb
  obtain ⟨h₅,hpa,h₃,_⟩ := remaining hh hno hc he
  rw [Source.contacts h.ne] at ht
  have aux (r : V) (hr : r = p ∨ r = a) (ht : (neigh G r ∩ Y).card = 2) :
      Residual G p a c x r Y C act := by
    obtain ⟨hd,ho,he⟩ := hb.terminal h hr ht hquiet
    exact ⟨hi,hpa,h₃,hx,hb,hquiet,hr,hd,ht,ho,he,hb.odd h⟩
  by_cases hpp : (neigh G p ∩ Y).card = 2
  · exact ⟨x,p,Y,aux p (.inl rfl) hpp⟩
  by_cases haa : (neigh G a ∩ Y).card = 2
  · exact ⟨x,a,Y,aux a (.inr rfl) haa⟩
  obtain ⟨h1,_⟩ := opposite hh h₃ he hpa hb (card_pos.mp (by omega)) (card_pos.mp (by omega))
  exact (hn (.inl h1)).elim

theorem remnant_leaf (h : Residual G p a c x r Y C act) (hg : Components G p a C act)
    (he : act c) (hn : ¬ Run G act p a) : Leaf G r c x Y := by
  have hi := h.branch.start
  have hr : ¬ Source.Inner p a r := by
    have := h.terminal
    unfold Source.Inner
    tauto
  have hrc : r ≠ c := fun e => hr (e.symm ▸ hi)
  have miss : ¬ G.Adj r c := by
    intro hc
    obtain ⟨j,hj,_,hrj,_⟩ := h.direct
    have ht := hg.joined h.connected ⟨_,hi,he⟩
    exact hn (.inr (.inr (rule ht hi he h.source hc.symm
      (.inr ⟨hr,j,h.branch.inside _ hj,ne_of_mem_of_not_mem hj h.branch.incoming,hrj⟩))))
  refine ⟨hrc,miss,fun h' => hr (h.branch.inside _ h'),h.branch.incoming,h.branch.outgoing,
    h.branch.head,h.branch.cubic,h.contacts,h.remaining,?_⟩
  intro i hi' hir j hj hij
  by_cases hii : Source.Inner p a i
  · exact h.branch.only i hii hi' j hj hij
  have ht := h.branch.attachments
  rw [Source.contacts hg.ne] at ht
  have hh := h.contacts
  have hh' := card_pos.mpr (show (neigh G i ∩ Y).Nonempty from
    ⟨j,mem_inter.mpr ⟨mem_neigh.mpr hij,hj⟩⟩)
  have : i = p ∨ i = a := by unfold Source.Inner at hii; tauto
  rcases h.terminal with rfl|rfl <;> rcases this with rfl|rfl <;> first | contradiction | omega

end RedPlan
end Poly.Layout.Physical
