import Poly.QuietSheetResult
import Poly.RedRunScheme

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block Gap.Slots
variable {p q : ↥(fiber k)}
open Gap.Source
variable {Z : Finset (Fin n)} {x y : ↥Z} {i j : X.Wire} {s : Sheet}

def swapSheet (s : Sheet) : Sheet := ((s.1.1,s.1.2.2,s.1.2.1),s.2)

def leafSheets (p : Layout.Input) (w : Solution) (i : ℕ) :=
  sheets p w i ++ (sheets p w i).map swapSheet

theorem leafSheets_time : ComputableInPolyTime
    (fun x : Desk => leafSheets x.1.1 x.1.2 x.2) EDesk (encList ESheet) := by
  have hs : ComputableInPolyTime swapSheet ESheet ESheet := by
    unfold swapSheet ESheet
    fun_prop
  exact listAppend' sheets_time (mapWithInput (f:=fun _ => swapSheet)
    sheets_time (hs.comp (snd _ _)))

structure LeafSheetSpec (h : Recorded d C) (hw : Written d C X w) (k : C.Piece)
    (Z : Finset (Fin n)) (x y : ↥Z) (i j : X.Wire) (s : Sheet) : Prop where
  sub : Z ⊆ fiber k
  quiet : ∀ v ∈ Z, v ≠ y.val → ¬ X.Active k v
  distinct : x ≠ y
  diff : i ≠ j
  cut : Accounts.crosses X.a X.b (fiber k) Z = {i,j}
  left : OuterSite X.a X.b Z i x.val
  right : OuterSite X.a X.b Z j y.val
  verts : ∀ v : Fin n, v.val ∈ s.1.1 ↔ v ∈ Z
  first : s.1.2.1 = ((encoding h hw).idx i).val
  second : s.1.2.2 = ((encoding h hw).idx j).val
  outside : ∀ b (u v : Fin n), ¬ (u ∈ Z ∧ v ∈ Z) → s.mat n b u v = 0
  physical : ∀ b, Replacement.Physical (Blocks.part C.packing Z) (s.state Z b)
  odd : ∀ b v, Odd (Gap.deg (s.state Z b) v) ↔ b = true ∧ (v = x ∨ v = y)
  bound : Gap.length (s.state Z false) + 2 * Gap.length (s.state Z true) ≤ 4 * (Z.card : ℝ) - 6

theorem LeafSheetSpec.parity (hs : LeafSheetSpec h hw k Z x y i j s) (B : X.Wire → Bool)
    (hb : ∀ v, Even ((Labelled.inc X.a X.b v).filter fun e => B e).card) (v : ↥Z) :
    Odd (Gap.deg (s.state Z (B i)) v) ↔ Odd (Accounts.marks X.a X.b Z B v.val) := by
  have hn := Subtype.val_injective.ne hs.distinct
  have hm := parity_two (S:=Z) (fun e => (X.physical e).ne) hb hn
    (by
      intro u hu hux huy
      rw [inner_away hs.sub hs.cut hs.left hs.right u hu hux huy]
      exact hs.quiet _ hu huy)
  have ho : Odd (Accounts.marks X.a X.b Z B x.val) ↔ B i = true := by
    have he := X.quiet (k:=k) B hb x.val (fun _ => hs.quiet _ x.property hn)
    have hne : i ∉ Missing.inner X.a X.b Z x.val := by
      intro hi
      have hh := (mem_filter.mp hi).2
      have hx := hs.left
      unfold OuterSite at hx
      grind
    unfold Accounts.marks at he ⊢
    rw [inner_at hs.sub hs.cut hs.left hs.right hs.distinct,filter_insert] at he
    have hn' : i ∉ (Missing.inner X.a X.b Z x.val).filter (fun e => B e) :=
      fun h => hne (mem_filter.mp h).1
    cases hi : B i <;> simp [hi,hn',Nat.even_add,Nat.not_even_iff_odd] at he ⊢ <;> exact he
  rw [hs.odd,hm,flag,decide_eq_true_eq]
  simp only [Subtype.val_inj]
  exact and_congr ho.symm Iff.rfl

theorem LeafSheetSpec.price (hs : LeafSheetSpec h hw k Z x y i j s) {I : Type} [Fintype I]
    {w : I → ℝ} (hw : ∑ t, w t = 1) (p : I → Bool)
    (ht : (∑ t, if p t then w t else 0) = 2 / 3) :
    ∑ t, w t * (3 * Gap.length (s.state Z (p t))) ≤ 4 * (Z.card:ℝ) - 6 := by
  have hf : (∑ t, if p t = false then w t else 0) = 1 / 3 := by
    have ha : (∑ t, if p t = false then w t else 0) +
        (∑ t, if p t then w t else 0) = 1 := by
      rw [← sum_add_distrib,← hw]
      exact sum_congr rfl (by intro t _;cases p t <;> simp)
    linarith
  rw [Weave.states_mean p w (fun a => 3 * Gap.length (s.state Z a)),Fintype.sum_bool,hf,ht]
  linarith [hs.bound]

end Poly.Layout.Physical.Remote
