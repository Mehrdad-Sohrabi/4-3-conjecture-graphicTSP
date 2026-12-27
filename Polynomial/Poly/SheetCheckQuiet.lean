import Poly.SheetCheckResult
import Poly.QuietSheetResult
import Poly.DualRunResult
import Poly.TrimBonusOrder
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

def checkedQuiet (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) (u : Sheet) :=
  checked j w i D u && (graph j.1 w.1).verts.all fun v =>
    !(u.1.1.contains v) || (row (dropTable j w) v).isEmpty

theorem checkedQuiet_iff {u : Sheet} (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k) :
    checkedQuiet (job d C r) w (name d C k) D u = true ↔
      ∃ (Z : Finset (Fin n)) (x y : ↥Z) (i j : X.Wire), SheetSpec h hw k Z x y i j u ∧
        (∀ e, X.a e ∈ Z ∨ X.b e ∈ Z → ((encoding h hw).idx e).val ∉ D) ∧
        (∀ e, X.a e ∈ Z → X.b e ∈ fiber k) := by
  have hv : (graph (job d C r).1 w.1).verts = List.range n := (tape h hw).verts
  simp only [checkedQuiet,Bool.and_eq_true,checked_iff h hw,hv,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨Z,x,y,i,j,hz,hd⟩,ht⟩
    refine ⟨Z,x,y,i,j,hz,hd,?_⟩
    intro e he
    by_contra hn
    let v : ↥(fiber k) := ⟨X.a e,hz.sub he⟩
    have he₁ := (ht _ (X.a e).isLt).resolve_left (not_not.mpr ((hz.verts _).mpr he))
    have he₂ := (drop_pin h hw ho r v).mpr ⟨e,mem_filter.mpr ⟨mem_univ _,v.property,hn⟩,rfl⟩
    exact (by decide : true ≠ false) (he₁.symm.trans he₂)
  rintro ⟨Z,x,y,i,j,hz,hd,ht⟩
  refine ⟨⟨Z,x,y,i,j,hz,hd⟩,?_⟩
  intro a ha
  apply or_iff_not_imp_left.mpr
  intro hu
  let v : Fin n := ⟨a,ha⟩
  have he := (hz.verts v).mp (not_not.mp hu)
  apply Bool.eq_true_of_not_eq_false
  intro hn
  obtain ⟨e,he',hh⟩ := (drop_pin h hw ho r ⟨v,hz.sub he⟩).mp hn
  exact (mem_filter.mp he').2.2 (ht e (hh.symm ▸ he))

theorem checkedQuiet_time {α : Type} {e : α ↪ List Bool} {j : α → Job} {W : α → Solution}
    {i : α → ℕ} {A : α → List ℕ} {u : α → Sheet}
    (hj : ComputableInPolyTime j e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime i e encUnary) (ha : ComputableInPolyTime A e EL)
    (hu : ComputableInPolyTime u e ESheet) :
    ComputableInPolyTime (fun a => checkedQuiet (j a) (W a) (i a) (A a) (u a)) e encBool := by
  have hg := Physical.graph_time.comp (hj.fst'.prod hw.fst')
  have ht : ComputableInPolyTime (fun a => dropTable (j a) (W a)) e ER :=
    ramps_time hg (ranks_time hj.fst'.snd' hw)
  have hv := GraphicTSP.Matching.verts' hg
  unfold checkedQuiet
  apply bool_and' (checked_time hj hw hi ha hu)
  fun_prop

theorem patch_quiet (hu : ExitShape X r k p q) (hs : RedPatch X k p q S) :
    ∀ e, X.a e ∈ zone S → X.b e ∈ fiber k := by
  intro e he
  let i : ↥(fiber k) := ⟨X.a e,zone_sub S he⟩
  have hi := (in_zone i).mp he
  have hp : i ≠ p := fun h => hs.1 (h ▸ hi)
  have hq : i ≠ q := fun h => hs.2.1 (h ▸ hi)
  have h₀ := hu.alone _ i.property (Subtype.val_injective.ne hp) (Subtype.val_injective.ne hq)
  by_contra hn
  have hh : e ∈ Missing.ports X.a X.b (fiber k) i.val :=
    mem_filter.mpr ⟨mem_univ _,rfl,hn⟩
  rw [h₀] at hh
  exact notMem_empty e hh

end Poly.Layout.Physical.Remote
