import Poly.RedRunLeafPair

/-! # A valid terminal order is always among the polynomially many candidates -/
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

theorem leaf_winner (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hn : 3 ≤ (fiber k).card) (hu : RedDepart X r k p q) (hne : p ≠ q)
    (hl : RedLeaf X k p q) :
    ∃ z ∈ leafOffers (job d C r) w (name d C k),
    ∃ u ∈ leafSheets (graphInput G,d) w (name d C k),
    ∃ (Z : Finset (Fin n)) (x y : ↥Z) (i j : X.Wire),
      LeafSheetSpec h hw k Z x y i j u ∧
      ∀ P A B, LeafWork X r k (fun i => leafRank (job d C r) w (name d C k) z i.val) P A B →
      LeafPass Z x.val y.val i j P A B := by
  obtain ⟨c,a,Y,hc,hp,hL,x,y,i,j,u,hu',hs,hx,hy,hi,t,ht,hj⟩ := leaf_sheet h hw hl
  obtain ⟨hz,ha,hb,hr⟩ := stage_leaf_choice h hw ho hn hu hne hc hL hp
  refine ⟨_,hz,u,hu',_,x,y,i,j,hs,?_⟩
  intro P A B b
  rw [hx,hy]
  have hqt : (Contraction.inside k).Adj q t := by
    have h₁ := q.property
    have h₂ := t.property
    have hg := (X.interior k (e:=j) (by grind) (by grind)).1
    change C.packing.Adj q.val t.val
    rcases hj with ⟨he,hf⟩|⟨he,hf⟩
    · rwa [← he,← hf]
    rw [← he,← hf]
    exact hg.symm
  obtain ⟨hai,hbi⟩ := b.directed c a i hi hr
  obtain ⟨haj,hbj⟩ := b.directed q t j hj (hb t hqt (fun h => ht (mem_insert_of_mem h)))
  have hflow := b.flow hu hne hL hp ha hs.cut hai haj
  have hnot : A i ∉ zone (insert q Y) := by simp [hai,in_zone,hL.distinct.symm,hL.before]
  have hb' : B j ∈ fiber k := hbj.symm ▸ t.property
  have hq : q.val ∈ zone (insert q Y) := by simp [in_zone]
  have hsize := b.two hu hne hq hs.cut hnot haj hb' hflow
  have hnp : ¬Contraction.Plain k := fun hh => hne (Subtype.ext
    (hh _ _ (mem_fiber.mp p.property) (mem_fiber.mp q.property)))
  have heq := b.paired hnp haj hb' hsize (b.left hL ha)
  exact ⟨hbi,haj,hflow,heq,heq.symm ▸ hsize⟩

end Poly.Layout.Physical.Remote
