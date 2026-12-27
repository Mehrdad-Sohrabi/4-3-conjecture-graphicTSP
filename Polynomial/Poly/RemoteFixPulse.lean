import Poly.RemoteRunFlag
import Gap.PivotRepair

/-! # The two signals used to restore a redirected cycle -/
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


def pulse (d : Record) (R Q : Rows) (t : ℕ) (x : List Bool) (side : Bool) :=
  let b := otherPort d R t
  let v := if (row Q b).isEmpty then port d R t else b
  if side then x.getD (slot R v) false else gateBit Q v x

@[fun_prop] theorem pulse_time {α : Type} {e : α ↪ List Bool}
    {D : α → Record} {R Q : α → Rows} {t : α → ℕ} {x : α → List Bool} {f : α → Bool}
    (hd : ComputableInPolyTime D e ERecord) (hr : ComputableInPolyTime R e ER)
    (hq : ComputableInPolyTime Q e ER) (ht : ComputableInPolyTime t e encUnary)
    (hx : ComputableInPolyTime x e Program.EB) (hf : ComputableInPolyTime f e encBool) :
    ComputableInPolyTime (fun z => pulse (D z) (R z) (Q z) (t z) (x z) (f z)) e encBool := by
  unfold pulse
  fun_prop

theorem scan (hq : Outer.Requests (code ho hL) Q (req L P))
    (hz : Outer.Bundled (code ho hL) (req L P) p) (hl : L k = some l) :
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
    apply no_split_even (Batch.valid L).loopless (((law hz).restrict (fiber k)).even i) _ ha
    rw [← (Batch.valid L).inner_eq]
    exact filter_subset _ _
  have hi : l.incoming B = false := by
    rw [Pivot.incoming,flag,decide_eq_false_iff_not,← Nat.not_even_iff_odd]
    exact not_not.mpr hh
  rw [hi,l.flag_pair]

end Poly.Layout.Physical.Remote
