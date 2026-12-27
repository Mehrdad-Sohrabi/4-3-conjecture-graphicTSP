import Poly.MarkReduced
import Poly.SortedSafe

/-! # When the circuit branch of the computed table can hold two exits -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {G : MGraph} {v : Fin n} {q : Bool}
  {s w : List ℕ} {P : Fin n → Finset X.Wire} {c : ℝ}


noncomputable section
open Poly.Layout.Physical

theorem hold_ports (hd : X.Down k) (hv : v ∈ fiber k)
    (hcard : (Missing.ports X.a X.b (fiber k) v).card = 2)
    (hs : Safe X.a X.b v (fun e => decide (e ∈ Missing.ports X.a X.b (fiber k) v))) :
    CanHold X k := by
  refine ⟨v,hv,_,hcard,?_,hs⟩
  intro e he
  obtain ⟨_,ha,hb⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨mem_univ _,ha,?_⟩
  rw [← ha]
  exact hd e (ha.symm ▸ hv) hb

theorem hold_same (hd : X.Down k) (hv : v ∈ fiber k) (h : X.Together k v) (ht : X.Through k) :
    CanHold X k := by
  refine ⟨v,hv,_,h.1,?_,X.together_safe h ht hv⟩
  intro e he
  have ha := h.2 e he
  obtain ⟨_,hi,hb⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨mem_univ _,ha,?_⟩
  rw [← ha]
  exact hd e hi hb

theorem hold_triple (hl : X.LinkedExits k) (h : X.ProtectedTriple k) :
    CanHold X k ∧ (X.outs k).card ≤ 3 := by
  obtain ⟨hd,_,e,d,f,hout,hd',he,hne,_⟩ := h
  have ie : e ∈ X.outs k := by simp [hout]
  have id : d ∈ X.outs k := by simp [hout]
  have iff' : f ∈ X.outs k := by simp [hout]
  have hv := (mem_filter.mp ie).2.1
  refine ⟨hold_ports hd hv ?_ (linked_ports hl ie iff' hne),?_⟩
  · have hu : Missing.ports X.a X.b (fiber k) (X.a e) = {e,d} := by
      ext g
      constructor
      · intro hg
        obtain ⟨_,ha,hb⟩ := mem_filter.mp hg
        have hh : g ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,ha.symm ▸ hv,hb⟩
        simp only [hout,mem_insert,mem_singleton] at hh ⊢
        grind
      intro hg
      simp only [mem_insert,mem_singleton] at hg
      rcases hg with rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp ie).2.2⟩
      exact mem_filter.mpr ⟨mem_univ _,he.symm,(mem_filter.mp id).2.2⟩
    rw [hu,card_pair hd']
  rw [hout]
  refine (card_insert_le _ _).trans ?_
  have : ({d,f} : Finset X.Wire).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  omega

def ShortCircuit (X : Wiring C.packing M) (k : C.Piece) :=
  C.allowance k = 0 ∧ (X.ProtectedTriple k ∨ ((X.outs k).card = 2 ∧ X.Separate k))

theorem circuit_units (hl : X.LinkedExits k) (ht : X.Admissible k)
    (hp : ¬Contraction.Plain k) (hn : ¬ShortCircuit X k) :
    Physical.charge X v k ≤ 2 + C.allowance k := by
  unfold Physical.charge
  rcases ht with ⟨ha,hp'⟩|h
  · have hu := ha.2.2.1
    by_cases hz : C.allowance k = 0
    case neg => split <;> omega
    by_cases h₂ : (X.outs k).card = 2
    case neg => split <;> omega
    have hns : ¬X.Separate k := fun hh => hn ⟨hz,.inr ⟨h₂,hh⟩⟩
    obtain ⟨w,hw,hh⟩ := (X.together_or_separate k hu).resolve_left hns
    have hh' := hold_same ha.1 hw hh ((hp' hp h₂).resolve_right hns)
    simp [hh',h₂]
  have h₁ : C.allowance k ≠ 0 := fun hh => hn ⟨hh,.inl h⟩
  obtain ⟨hhold,h₃⟩ := hold_triple hl h
  simp only [hhold,not_true_eq_false,and_false,ite_false]
  omega

end
end Poly.Layout.Mandate
