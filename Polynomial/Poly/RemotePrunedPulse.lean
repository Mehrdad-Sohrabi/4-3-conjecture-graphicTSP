import Poly.PruneJointSpec
import Poly.RemoteFixRestore
import Poly.RelayLaw

/-! Parity at every vertex and marginals at the redirected members suffice
for recovering the two signals on a graph with inactive edge positions. -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

open Poly.Kernel Gap.Labelled Gap.Circle.Stem
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

variable {h : Recorded d C} {hw : Written d C X w}

variable {ho : Downward X} {hL : Oriented h hw r S L} {p : Coupling.Law (List Bool)}
    {Q : Rows} {l : X.Pivot k}

open Poly.Weave.Hybrid

variable {D : List ℕ}

theorem pruned_even (hz : Outer.Pruned.Spec (code ho hL) D (req L P) p) (i : Idx p) (v : Fin n) :
    Even ((inc (Batch.source L) X.b v).filter fun e => (encoding h hw).row p i e).card := by
  rw [← (same L).at_site]
  exact hz.even i v

theorem pruned_site
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → L (C.owner (X.a e)) = none)
    (hz : Outer.Pruned.Spec (code ho hL) D (req L P) p) (hl : L k = some l) :
    SiteLaw (Batch.source L) X.b (fiber k) (weight p) ((encoding h hw).row p) := by
  refine ⟨fun i => (hz.positive i).le,hz.unit,pruned_even hz,?_⟩
  intro e he
  apply hz.marginal
  intro hh
  have ha : C.owner (X.a e) = k := ((Batch.valid L).same e).symm.trans (mem_fiber.mp he)
  have hb := hd e hh
  rw [ha,hl] at hb
  contradiction

theorem pruned_scan (hq : Outer.Requests (code ho hL) Q (req L P))
    (hz : Outer.Pruned.Spec (code ho hL) D (req L P) p) (hl : L k = some l) :
    let u := (X.a l.e).val
    let v := (X.a l.d).val
    let z := if (row Q v).isEmpty then u else v
    ∃ a : X.Wire, z = (X.a a).val ∧ a ∈ X.outs k ∧ (req L P (X.a a)).card = 2 ∧
      ∀ i, let B := (encoding h hw).row p i
           B a = flag (req L P (X.a a)) B ↔ B l.d = l.incoming B := by
  intro u v z
  have he : row Q v ≠ [] ↔ (req L P (X.a l.d)).Nonempty := by
    have hh : (newTape ho hL).Lists (row Q v) (req L P (X.a l.d)) := hq.mem _
    exact (not_congr ((newTape ho hL).empty_iff hh)).trans ne_empty_iff_nonempty
  rw [changed_req hl l.right,Pivot.request,ite_eq_right l.ne.symm] at he
  by_cases ha : l.active (Batch.source L)
  · rw [ite_eq_left ⟨rfl,ha⟩] at he
    have hn := he.mpr (card_pos.mp (by rw [l.two _ l.right];decide))
    refine ⟨l.d,ite_eq_right (by simpa [List.isEmpty_iff] using hn),l.last,?_⟩
    rw [changed_req hl l.right,Pivot.request,ite_eq_right l.ne.symm,ite_eq_left ⟨rfl,ha⟩]
    exact ⟨l.two _ l.right,fun _ => Iff.rfl⟩
  have hn : row Q v = [] := by simpa [ha] using he
  refine ⟨l.e,ite_eq_left (List.isEmpty_iff.mpr hn),l.first,?_⟩
  rw [changed_req hl l.left,Pivot.request,ite_eq_left rfl]
  refine ⟨l.size,?_⟩
  intro i B
  have hh : Even ((X.insideAt k (X.a l.d)).filter fun e => B e).card := by
    apply no_split_even (Batch.valid L).loopless (pruned_even hz i) _ ha
    rw [← (Batch.valid L).inner_eq]
    exact filter_subset _ _
  have hi : l.incoming B = false := by
    rw [Pivot.incoming,flag,decide_eq_false_iff_not,← Nat.not_even_iff_odd]
    exact not_not.mpr hh
  rw [hi,l.flag_pair]

theorem pruned_signals (hq : Outer.Requests (code ho hL) Q (req L P))
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → L (C.owner (X.a e)) = none)
    (hz : Outer.Pruned.Spec (code ho hL) D (req L P) p) (hl : L k = some l) :
    let f := fun i => pulse d (dropTable (job d C r) w) Q (name d C k) (state p i)
    (∀ c, Circle.Marginal (weight p) (fun i => f i c) (2/3)) ∧
    ∀ i, f i true = f i false ↔
      (encoding h hw).row p i l.d = l.incoming ((encoding h hw).row p i) := by
  intro f
  obtain ⟨a,ha,hh,hc,he⟩ := pruned_scan hq hz hl
  have h₁ (i) : f i true = (encoding h hw).row p i a := by
    dsimp only [f,pulse]
    rw [(hL.located hl).right,(hL.located hl).left,ha,slot_eq h hw (ho k) l a hh]
    rfl
  have h₂ (i) : f i false = flag (req L P (X.a a)) ((encoding h hw).row p i) := by
    dsimp only [f,pulse]
    rw [(hL.located hl).right,(hL.located hl).left,ha]
    exact read_pair hq hc p i
  constructor
  · intro c
    cases c
    · simp only [h₂]
      exact hz.frequencies _ (card_pos.mp (hc ▸ (by decide : 0 < 2)))
    simp only [h₁]
    exact (pruned_site hd hz hl).marginal a
      (mem_fiber.mpr (((Batch.valid L).same a).trans (mem_fiber.mp (mem_filter.mp hh).2.1)))
  intro i
  rw [h₁,h₂]
  exact he i

end Poly.Layout.Physical.Remote
