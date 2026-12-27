import Poly.CoupleSplice
import Poly.CoupleCut

/-! # Reading the terminal states from graph identifications

The input representation only specifies how to match vertices and
selected edges to each other. The cycle count, degree two condition
and resulting terminal cost obligations are theorems.
-/

namespace Poly.Coupling.Source
open GraphicTSP Stack Stack.Bits Physical
attribute [local instance] Realization.e Realization.w Realization.d Realization.eqw

variable {V E : Type} [Fintype V] [DecidableEq V]
    {G J : MGraph} {s t : ℕ} {F z : List Bool} {T : ℕ → ℕ}

omit [DecidableEq V] in
theorem order [Fintype E] {M : Multi V E} {ν : V → ℕ}
    (h : Display J z M ν) (hw : J.WF) : J.card = Fintype.card V := by
  let f (i : V) : ↥J.verts.toFinset := ⟨ν i,List.mem_toFinset.mpr (h.mem i)⟩
  have hb : Function.Bijective f := by
    constructor
    · exact fun _ _ he => h.inj (congrArg Subtype.val he)
    intro i
    obtain ⟨v,hv⟩ := h.onto i.val (List.mem_toFinset.mp i.property)
    exact ⟨v,Subtype.ext hv⟩
  rw [Fintype.card_congr (Equiv.ofBijective f hb),Fintype.card_coe,
    List.toFinset_card_of_nodup hw.1]
  rfl

def FrontTwo (J : MGraph) (z : List Bool) (r : Realization V G F s t)
    (active : Bool) (T : ℕ → ℕ) :=
  (∃ ν : V → ℕ, if active then Display J z (r.M.add r.p r.q) ν else Display J z r.M ν) ∧
  T = terminals active (r.record.name (r.f r.p)) (r.record.name (r.f r.q))

def FrontThree (J : MGraph) (z : List Bool) (r : Realization V G F s t)
    (T : ℕ → ℕ) :=
  (∃ ν : Option V → ℕ, Display J z (r.M.hub r.p r.q) ν) ∧
  T = terminals true (r.record.name (r.f r.p)) (r.record.name (r.f r.q))

theorem FrontTwo.realize {r : Realization V G F s t} {active : Bool}
    (h : FrontTwo J z r active T) (hw : J.WF) (hx : Regular J z) :
    J.card = Fintype.card V ∧ r.dummyFactor active (cycles J z) T := by
  obtain ⟨⟨ν,h⟩,ht⟩ := h
  cases active <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    Realization.dummyFactor] at h ⊢ <;>
    exact ⟨order h hw,(h.factor hw).mp hx,h.count hw,ht⟩

theorem FrontThree.realize {r : Realization V G F s t}
    (h : FrontThree J z r T) (hw : J.WF) (hx : Regular J z) :
    J.card = Fintype.card (Option V) ∧ r.hubFactor (cycles J z) T := by
  obtain ⟨⟨ν,h⟩,ht⟩ := h
  exact ⟨order h hw,(h.factor hw).mp hx,h.count hw,ht⟩

end Poly.Coupling.Source
