import Poly.RedRunLeafPass

/-! # Internal incidence at the terminal of a one-sided branch -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {p q c x : ↥(fiber k)} {s : Weave.Trio}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay Gap.Source Gap.Slots Gap.Shore

variable {F : Fin n → ℕ} {A B : X.Wire → Fin n} {Y : Finset ↥(fiber k)}
    {i j : X.Wire} {t : ↥(fiber k)} {Z : Finset (Fin n)}

theorem LeafWork.reverse (b : LeafWork X r k F P A B) : Flip A B X.a X.b (fiber k) := by
  intro e
  rcases b.flip e with ⟨ha,hb⟩|⟨ha,hb,h₁,h₂⟩
  · exact .inl ⟨ha.symm,hb.symm⟩
  exact .inr ⟨hb.symm,ha.symm,ha.symm ▸ h₂,hb.symm ▸ h₁⟩

theorem LeafWork.directed (b : LeafWork X r k F P A B) (u v : ↥(fiber k)) (i : X.Wire)
    (he : (X.a i = u.val ∧ X.b i = v.val) ∨ (X.a i = v.val ∧ X.b i = u.val))
    (hr : F v.val < F u.val) : A i = u.val ∧ B i = v.val := by
  have hs := b.flip i
  have hd := b.rank i (by have := u.property;have := v.property;grind)
    (by have := u.property;have := v.property;grind)
  grind

theorem LeafWork.adj (b : LeafWork X r k F P A B) (e : X.Wire) (u v : ↥(fiber k))
    (ha : A e = u.val) (hb : B e = v.val) : (Contraction.inside k).Adj u v := by
  have hi := u.property
  have hj := v.property
  have hf := b.flip e
  have hg := (X.interior k (e:=e) (by grind) (by grind)).1
  change C.packing.Adj u.val v.val
  rcases hf with ⟨he,hf⟩|⟨he,hf,_⟩
  · rwa [← ha,← hb,he,hf]
  rw [← ha,← hb,he,hf]
  exact hg.symm

theorem LeafWork.left (b : LeafWork X r k F P A B)
    (hL : Leaf (Contraction.inside k) q c x Y)
    (hy : ∀ i ∈ Y, F q.val < F i.val) :
    ∃ e, A e ∈ fiber k ∧ B e = q.val := by
  obtain ⟨u,hu⟩ := card_pos.mp (hL.contacts.symm ▸ (by decide : 0 < 2) :
    0 < (neigh (Contraction.inside k) q ∩ Y).card)
  obtain ⟨ha,hb⟩ := mem_inter.mp hu
  have hh : (Contraction.core C.packing).Adj u.val q.val :=
    Contraction.internal.mpr ⟨(mem_neigh.mp ha).symm,
      (mem_fiber.mp u.property).trans (mem_fiber.mp q.property).symm⟩
  obtain ⟨i,hi⟩ := X.kept hh
  obtain ⟨hi,hj⟩ := b.directed u q i hi (hy u hb)
  exact ⟨i,hi.symm ▸ u.property,hj⟩

theorem LeafWork.paired (b : LeafWork X r k F P A B)
    (hn : ¬ Contraction.Plain k) (hj : A j = q.val) (ht : B j ∈ fiber k)
    (hs : (exits A q.val).card = 2) (hl : ∃ e, A e ∈ fiber k ∧ B e = q.val) :
    P q.val = exits A q.val := by
  have hm := X.member k C.subcubic (three k hn)
  obtain ⟨d,hd,hbd⟩ := hl
  have hi : B j ≠ q.val := hj ▸ (b.flip.host X.physical j).ne.symm
  have had : A d ≠ q.val := hbd ▸ (b.flip.host X.physical d).ne
  have he : j ∈ exits A q.val := mem_filter.mpr ⟨mem_univ _,hj⟩
  have hf := b.best q.val q.property
  have ht' : (P q.val).Nonempty := by
    apply hf.finds
    refine ⟨exits A q.val,hs,Subset.rfl,b.reverse.safe ?_⟩
    exact ⟨j,d,B j,A d,decide_eq_true he,
      decide_eq_false (fun hh => had (mem_filter.mp hh).2),.inl ⟨hj,rfl⟩,
      .inr ⟨hbd,rfl⟩,b.flip.bypass hm q.val q.property _ ht _ hd hi had⟩
  obtain ⟨hc,hsub,_⟩ := hf.sound ht'
  exact eq_of_subset_of_card_le hsub (by rw [hc,hs])

end Poly.Layout.Physical.Remote
