import Poly.RedRunStageBid

/-! # Freezing the one-sided branch order on the original graph -/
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


theorem stage_original (H : MGraph) : Outer.Pruned.shrink H [] = H := by
  have hm : (Outer.Pruned.keep H []).map H.endsN = H.edges := by
    simp only [Outer.Pruned.keep,Outer.indices,List.contains_nil,Bool.not_false,List.filter_true]
    apply List.ext_getElem
    · simp
    intro i hi hi'
    rw [List.getElem_map,List.getElem_range]
    exact H.endsN_eq hi'
  rw [Outer.Pruned.shrink,hm]

open Mandate.Staged
def leafInput (j : Job) (w : Solution) (i : ℕ) :=
  Mandate.instanceFor (graph j.1 w.1) (row (fibers j.1.2) i) (physicalRanks j.1.2 w) false

def leafOffers (j : Job) (w : Solution) (i : ℕ) :=
  offers (leafInput j w i) (allowance j.1.2 i + 1)

def leafTickets (j : Job) (w : Solution) (i : ℕ) (z : Quadruple) :=
  let p := leafInput j w i
  Mandate.requests p.1.1 ((List.range p.1.1.verts.length).map (Mandate.Staged.exitsAt p z))

def leafRank (j : Job) (w : Solution) (i : ℕ) (z : Quadruple) :=
  Mandate.Staged.weight (graph j.1 w.1) (row (fibers j.1.2) i) z

theorem stage_leaf_choice (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hn : 3 ≤ (fiber k).card) (hu : RedDepart X r k p q) (hne : p ≠ q)
    (hc : RedCandidate X k p q c) {Y : Finset ↥(fiber k)}
    (b : Leaf (Contraction.inside k) q c x Y) (hp : p ∉ Y) :
    let z := (p.val.val,q.val.val,c.val.val,q.val.val)
    let f := leafRank (job d C r) w (name d C k) z
    z ∈ leafOffers (job d C r) w (name d C k) ∧
      (∀ i ∈ Y, f q.val.val < f i.val.val) ∧
      (∀ i : ↥(fiber k), (Contraction.inside k).Adj q i → i ∉ Y → f i.val.val < f q.val.val) ∧
      f x.val.val < f c.val.val := by
  let s := keepStage (room (graphInput G,d) (name d C k))
  have hs : subGraph d C k s = Contraction.inside k := stage_whole h k
  have hnp : ¬Contraction.Plain k := fun hh => hne (Subtype.ext
    (hh _ _ (mem_fiber.mp p.property) (mem_fiber.mp q.property)))
  have hb := X.internal_connected k hnp
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hc' : Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2 :=
    (sub_strong h k s).mpr (hs.symm ▸ hb)
  have hj := Shore.nonseparable hb hd
  have hconn := hj.connected (by rw [Fintype.card_coe];exact hn)
  have hd' : localDrop (job d C r) w (name d C k) s = [] := stage_drop _ _ _
  obtain ⟨hy,hv⟩ := stage_slot h hw ho r k s
  have hR := stage_read h hw ho r k s
  dsimp only at hR hy
  rw [hs] at hR
  obtain ⟨hr,hrel⟩ := stage_leaf hR
    (Outer.Pruned.shrink (graph (graphInput G,d) w.1) (localDrop (job d C r) w (name d C k) s)).verts.length
    hj hconn hc.1 hne.symm b hp
  have hf := stage_offer h hw ho hc' hn hu hne hc hc
    (stage_installed _ (hv p) (hv q) (hv c) (hv q)) (by dsimp only;rw [hs];exact hr)
    (b:=1) (.inr ⟨le_rfl,rfl⟩)
  dsimp only at hf
  rw [hd',stageInput,stage_original] at hf
  rw [hd',stage_original] at hrel
  exact ⟨hf,hrel⟩

end Poly.Layout.Physical.Remote
