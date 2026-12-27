import Poly.QuietSheet
import Poly.QuietSheetZone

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

open Gap.Replacement
variable {Z : Finset (Fin n)} {x y : ↥Z} {i j : X.Wire} {s : Sheet}

def Sheet.mat (s : Sheet) (n : ℕ) (b : Bool) := tourMatrix n (Patches.select s.2 b)

def Sheet.state (s : Sheet) (Z : Finset (Fin n)) (b : Bool) (x y : ↥Z) :=
  s.mat n b x.val y.val

structure SheetSpec (h : Recorded d C) (hw : Written d C X w) (k : C.Piece)
    (Z : Finset (Fin n)) (x y : ↥Z) (i j : X.Wire) (s : Sheet) : Prop where
  sub : Z ⊆ fiber k
  quiet : ∀ v ∈ Z, ¬ X.Active k v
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

theorem SheetSpec.price (hs : SheetSpec h hw k Z x y i j s) {I : Type} [Fintype I]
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

theorem zone_physical {m : ↥S → ↥S → ℕ}
    (hm : Replacement.Physical (Blocks.part (Contraction.inside k) S) m) :
    Replacement.Physical (Blocks.part C.packing (zone S)) (transport (zoneEquiv S) m) := by
  refine ⟨fun _ _ => hm.symm _ _,?_,?_⟩
  · intro i j hij
    apply hm.supp
    obtain ⟨u,rfl⟩ := (zoneEquiv S).surjective i
    obtain ⟨v,rfl⟩ := (zoneEquiv S).surjective j
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact hij
  intro U hp hn
  unfold transport
  rw [relabel_cut]
  exact hm.conn _ hp.map (relabel_proper _ hn)

end Poly.Layout.Physical.Remote
