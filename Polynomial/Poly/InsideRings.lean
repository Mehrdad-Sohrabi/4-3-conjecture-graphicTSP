import Poly.InsidePool
import Poly.RingRunBranches

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

theorem RingOffer.due (hm : Normal X r) (ht : RingOffer X r k) :
    InternalDue X r k := by
  obtain ⟨a,b,ha,hb,hh⟩ := ht
  refine ⟨3,⟨a,b,ha.isolated,.inr ⟨rfl,.inl hb⟩⟩,?_⟩
  unfold internalDemand
  by_cases he : k = r
  · subst k
    simp [hm.1]
  rw [ite_eq_right he]
  have := hh.resolve_left he
  omega

theorem pivot_sites (hm : Normal X r) (L : X.Pivot k) :
    ActivePair X k ⟨_,L.left⟩ ⟨_,L.right⟩ := by
  have hn : (⟨_,L.left⟩ : ↥(fiber k)) ≠ ⟨_,L.right⟩ :=
    fun h => L.ne (congrArg Subtype.val h)
  have hl := hm.2.2.2.1 k
  exact ⟨hn,X.linked_active C.subcubic L.first L.last rfl rfl hn (hl _ L.first _ L.last),
    X.linked_active C.subcubic L.last L.first rfl rfl hn.symm (hl _ L.last _ L.first),L.inactive⟩

theorem pivot_adjacent (hm : Normal X r) (hk : k ≠ r) (ho : C.Ordinary k) (L : X.Pivot k)
    (ha : C.packing.Adj (X.a L.e) (X.a L.d)) : InternalDue X r k := by
  refine ⟨3,⟨_,_,(pivot_sites hm L).isolated,.inr ⟨rfl,.inl ?_⟩⟩,?_⟩
  · exact Unlock.Bud.supplied (cycle_service (a:=⟨_,L.left⟩) (b:=⟨_,L.right⟩) X ho ha)
  rw [internalDemand,L.size,ite_eq_right hk]
  omega

end Poly.Layout.Physical
