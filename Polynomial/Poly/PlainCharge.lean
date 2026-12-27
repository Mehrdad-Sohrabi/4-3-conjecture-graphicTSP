import Poly.PlainAnswer
import Poly.DispatchPrice

/-! # From the stored edge to the paid request in the actual request bank -/
namespace Poly.Plain
open Poly.Layout Poly.Pathway Poly.Trim GraphicTSP GraphicTSP.Input Gap Gap.Contraction Gap.Ear Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {o x : C.Piece} {f : Frame} {hint : Layout.Pair}
variable {q : ↥(partSet d C f.2.1)} {a b : Layout.Edges d C f.1 f.2.1} {j : Job}

open Poly.Layout.Dispatch

theorem store_code (h : Recorded d C) {p : State} (hp : p.1 = (graphInput G,d))
    (bank : Bank) (v : Edge C.packing G) :
    register p (code v) bank =
      (hangingSet (graphInput G,d) (parcel p) (center p) (code v),code v) :: bank := by
  have H : (code v).1 < order d ∧ (code v).2 < order d := by
    rw [order_eq h]
    unfold Layout.code sorted
    split <;> exact ⟨Fin.isLt _,Fin.isLt _⟩
  simp [register,hp,code_ne v,H.1,H.2]

theorem charge (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    {p : State} (hp : p.1 = (graphInput G,d)) (hs : parcel p ⊆ pieces d)
    {g : C.Piece → C.Piece}
    (hb : Ear.Block C.exterior (partSet d C (parcel p)) (partSet d C (center p)) g)
    (bank : Bank) {q : ↥(partSet d C (center p))}
    {side : Edge C.packing G → Bool}
    {A : Course C.exterior (partSet d C (parcel p)) (partSet d C (center p)) side q}
    {z : Layout.Pair} (hz : Receipt C A z) :
    let new := book d C (register p z bank)
    Updates C.exterior (partSet d C (parcel p)) (book d C bank) new ∧
    PlainChoice C A new := by
  dsimp only
  rcases hz with ⟨rfl,ht⟩|⟨hne,⟨rfl,h₁⟩|⟨v,rfl,h₁,h₂,w,hw,ho,he⟩⟩
  · simp only [register,bne_self_eq_false,Bool.false_and,Bool.false_eq_true,ite_false]
    exact ⟨no_updates _ _ _,.inl ht⟩
  · simp only [register,bne_self_eq_false,Bool.false_and,Bool.false_eq_true,ite_false]
    exact ⟨no_updates _ _ _,.inr ⟨hne,h₁.imp id Or.inl⟩⟩
  obtain ⟨H,hh,hv,heq⟩ := hanging_spec h hs hb q.property hw ho he
  rw [store_code h hp,heq]
  obtain ⟨hu,hi⟩ := isolate_set h hg hn bank hh hv h₁ h₂
  exact ⟨hu,.inr ⟨hne,.inr (.inr hi)⟩⟩

end Poly.Plain
