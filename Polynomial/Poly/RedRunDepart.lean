import Poly.RedRunChoices
import Poly.RedRunExit

/-! # Choosing the principal exit and the optional second departure -/
namespace Poly.Layout.Physical.Remote
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source Gap.Missing
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
  {k r : C.Piece} {p q t c : ↥(fiber k)} {S : Finset ↥(fiber k)} {e d f : X.Wire}


def RedDepart (X : Wiring C.packing G) (r k : C.Piece) (p q : ↥(fiber k)) :=
  ExitShape X r k p q ∧ RedScheme X k p q ∧
    (p = q ∨ (p ≠ q ∧ X.Active k p.val ∧ X.Active k q.val ∧
      (Missing.ports X.a X.b (fiber k) q.val).card = 1 ∧ k ≠ r))

theorem red_depart_apart (hm : Normal X r) (he : e ∈ X.outs k) (hf : f ∈ X.outs k)
    (hp : X.a e = p.val) (hq : X.a f = q.val) (hne : p ≠ q)
    (ho : ∀ i ∈ X.outs k, X.a i = p.val ∨ X.a i = q.val)
    (hc : (X.outs k).card ≤ 3) (hs : ∀ i ∈ X.outs k, X.a i = q.val → i = f)
    (h : RedScheme X k p q) : RedDepart X r k p q := by
  have hu := red_exit_apart hm he hf hp hq hne ho hc hs
  refine ⟨hu,h,.inr ⟨hne,X.linked_active C.subcubic he hf hp hq hne (hm.2.2.2.1 k _ he _ hf),
    X.linked_active C.subcubic hf he hq hp hne.symm (hm.2.2.2.1 k _ hf _ he),?_,?_⟩⟩
  · refine le_antisymm (hu.low q.val q.property (Subtype.val_injective.ne hne.symm)) ?_
    rw [red_exit_filter X q.property]
    exact card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,hq⟩⟩
  rintro rfl
  simp [hm.1] at he

theorem red_depart_triple (hm : Normal X r) (hc : Mandate.Critical C k)
    (hs : 3 ≤ (activeVertices X k).card) (ht : X.ProtectedTriple k) :
    ∃ p q, RedDepart X r k p q := by
  have h₃ := red_protected_count ht
  obtain ⟨_,hr,e,d,f,ho,_,he,hne,hsite⟩ := ht
  have hie : e ∈ X.outs k := by simp [ho]
  have hif : f ∈ X.outs k := by simp [ho]
  let p : ↥(fiber k) := ⟨X.a e,(mem_filter.mp hie).2.1⟩
  let q : ↥(fiber k) := ⟨X.a f,(mem_filter.mp hif).2.1⟩
  have hn : p ≠ q := fun h => hne (congrArg Subtype.val h)
  have ha : X.Active k p.val :=
    X.linked_active C.subcubic hie hif rfl rfl hn (hm.2.2.2.1 k _ hie _ hif)
  have hb : X.Active k q.val :=
    X.linked_active C.subcubic hif hie rfl rfl hn.symm (hm.2.2.2.1 k _ hif _ hie)
  have hh (i) (hi : i ∈ X.outs k) : X.a i = p.val ∨ X.a i = q.val := by
    simp only [ho,mem_insert,mem_singleton] at hi
    change X.a i = X.a e ∨ X.a i = X.a f
    grind
  refine ⟨p,q,red_depart_apart hm hie hif rfl rfl hn hh h₃.le ?_ ?_⟩
  · intro i hi hij
    simp only [ho,mem_insert,mem_singleton] at hi
    change X.a i = X.a f at hij
    grind
  by_cases h₀ : C.allowance k = 0
  · have dp := (X.vertex_measure k Subset.rfl p).trans (Mandate.fixed_degree X hsite)
    exact (red_choice_zero hm hr h₀ hs hn ha hb hh).resolve_right
      (fun h => (by decide : (2 : ℕ) ≠ 3) (dp.symm.trans h.1))
  exact .inl (red_funded_protected hc (by omega) hs hn hsite)

end Poly.Layout.Physical.Remote
