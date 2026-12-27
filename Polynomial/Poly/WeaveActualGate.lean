import Poly.SortedPair
import Poly.WeaveDisjoint

/-! # Recognizing a transmitted pair state on the actual mixed recipe

An incidence on the exterior side can supply its own marginal.
Two such incidences can use the shared gate when both are descending.
The set to which a site is split can be replaced by its complement.
-/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Poly.Weave Poly.Kernel Poly.Weave.Hybrid Gap.Labelled
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}
    {v : Fin n} {a b : ↥(fiber k)}

noncomputable def boundaryAt (X : Wiring C.packing G) (k : C.Piece) (i : Fin n) :=
  inc X.a X.b i \ X.insideAt k i

def Detectable (X : Wiring C.packing G) (k : C.Piece) (i : Fin n) :=
  (boundaryAt X k i).card = 1 ∨
    Mandate.Eligible X.a X.b i (Physical.exitsAt X i) (boundaryAt X k i)

theorem exit_boundary (hv : v ∈ fiber k) : Physical.exitsAt X v ⊆ boundaryAt X k v := by
  intro e he
  obtain ⟨ha,hb⟩ := (mem_filter.mp he).2
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inl ha⟩,?_⟩
  intro hc
  exact hb.ne (X.level_eq k (mem_filter.mp hc).2.2 hv)

theorem Detectable.signal (h : Detectable X k v) (hv : v ∈ fiber k) (hp : GateAt X P k) :
    Signal X P k v := by
  refine ⟨boundaryAt X k v,.inr rfl,?_⟩
  rcases h with h|h
  · exact .inr h
  have he := hp _ hv
  have hm := he.finds ⟨_,h⟩
  have hs := he.sound hm
  have ht : P v = boundaryAt X k v :=
    eq_of_subset_of_card_le (hs.2.1.trans (exit_boundary hv)) (h.1.trans hs.1.symm).le
  exact .inl ⟨ht.symm,ht ▸ hm⟩

theorem visible (ha : X.Active k v) (hi : (boundaryAt X k v).card ≤ 2)
    (hd : boundaryAt X k v ⊆ Physical.exitsAt X v) : Detectable X k v := by
  obtain ⟨e,f,i,j,he,hf,ht,hu,ho⟩ := ha
  have hj : f ∈ boundaryAt X k v := mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,hu.imp And.left And.left⟩, of_decide_eq_false hf⟩
  have hn := card_pos.mpr (show (boundaryAt X k v).Nonempty from ⟨f,hj⟩)
  by_cases hh : (boundaryAt X k v).card = 1
  · exact .inl hh
  refine .inr ⟨by omega,hd,f,e,j,i,decide_eq_true hj,?_,hu,ht,fun S hS => (ho S hS).symm⟩
  exact decide_eq_false fun hm => (mem_sdiff.mp hm).2 (of_decide_eq_true he)

theorem visible_top (ha : X.Active k v) (hv : v ∈ fiber k)
    (hh : (boundaryAt X k v).card ≤ 2) (ho : X.OnlyOut k) (hd : X.Down k) :
    Detectable X k v := by
  refine visible ha hh ?_
  intro e he
  obtain ⟨hi,hn⟩ := mem_sdiff.mp he
  have hb : X.b e ∉ fiber k := fun hb => hn (mem_filter.mpr ⟨hi,ho e hb,hb⟩)
  have he := (mem_filter.mp hi).2.resolve_right (fun h => hb (h.symm ▸ hv))
  exact mem_filter.mpr ⟨mem_univ _,he,he ▸ hd e (he.symm ▸ hv) hb⟩

end Poly.Layout.Physical
