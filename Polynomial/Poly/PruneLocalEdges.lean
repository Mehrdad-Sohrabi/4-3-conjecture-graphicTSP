import Poly.PruneLocalSpec
import Poly.PruneBridgeLift

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}


theorem pruned_live (h : Recorded d C) (hw : Written d C X w)
    (r k : C.Piece) (s : Trio) (x y : ↥(fiber k)) (i : X.Wire)
    (hi : (X.a i = x.val ∧ X.b i = y.val) ∨ (X.a i = y.val ∧ X.b i = x.val)) :
    ((encoding h hw).idx i).val ∉ localDrop (job d C r) w (name d C k) s ↔
      (subGraph d C k s).Adj x y := by
  let H := room (graphInput G,d) (name d C k)
  let a := Physical.first X i
  let b := Physical.second X i
  have ha : (a = x.val ∧ b = y.val) ∨ (a = y.val ∧ b = x.val) := by
    have := sides X i
    unfold a b
    grind
  have hl : a < b := by
    have hh := (X.physical i).ne
    unfold a b Physical.first Physical.second
    split <;> omega
  have hm : (a.val,b.val) ∈ H.edges := by
    apply (in_room h k a b).mpr
    have hx := x.property
    have hy := y.property
    have ht : X.a i ∈ fiber k := hi.elim (fun u => u.1.symm ▸ hx) (fun u => u.1.symm ▸ hy)
    have hu : X.b i ∈ fiber k := hi.elim (fun u => u.2.symm ▸ hy) (fun u => u.2.symm ▸ hx)
    have hh := (X.interior k ht hu).1
    refine ⟨hl,?_⟩
    unfold a b
    rcases sides X i with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
    · exact ⟨ht,hu,hh⟩
    exact ⟨hu,ht,hh.symm⟩
  have hn : (b.val,a.val) ∉ (cut3 H s).edges :=
    fun he => hl.not_gt ((in_room h k _ _).mp (List.mem_filter.mp he).1).1
  rw [localDrop_iff h hw,sub_adj h]
  change (¬ ((a.val,b.val) ∈ H.edges ∧ (a.val,b.val) ∉ (cut3 H s).edges)) ↔ _
  simp only [hm,true_and,not_not]
  rcases ha with ⟨p,q⟩|⟨p,q⟩ <;> rw [← p,← q] <;> simp [H] at hn ⊢ <;> tauto

theorem sub_live (h : Recorded d C) (hw : Written d C X w)
    (r k : C.Piece) (s : Trio) (x y : ↥(fiber k)) :
    (subGraph d C k s).Adj x y ↔
      ∃ i, ((encoding h hw).idx i).val ∉ localDrop (job d C r) w (name d C k) s ∧
        ((X.a i = x.val ∧ X.b i = y.val) ∨ (X.a i = y.val ∧ X.b i = x.val)) := by
  constructor
  · intro hxy
    have hh : (Contraction.core C.packing).Adj x.val y.val :=
      Contraction.internal.mpr ⟨(sub_le h k s) hxy,
        (mem_fiber.mp x.property).trans (mem_fiber.mp y.property).symm⟩
    obtain ⟨i,hi⟩ := X.kept hh
    exact ⟨i,(pruned_live h hw r k s x y i hi).mpr hxy,hi⟩
  rintro ⟨i,hi,hi'⟩
  exact (pruned_live h hw r k s x y i hi').mp hi

end Poly.Layout.Physical.Remote
