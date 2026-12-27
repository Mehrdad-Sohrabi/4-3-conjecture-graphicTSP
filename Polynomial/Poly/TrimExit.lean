import Poly.TrimSafe
import Poly.TrimChoose
import Poly.PruneBridgeMember
import Poly.PruneBridgeThin

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}

open Gap.Slots
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}
  {p q c : ↥(fiber k)} {s : Trio}

structure ExitShape (X : Wiring C.packing G) (r k : C.Piece) (p q : ↥(fiber k)) : Prop where
  cap : (Missing.ports X.a X.b (fiber k) p.val).card ≤ 2
  pair : (Missing.ports X.a X.b (fiber k) p.val).card = 2 →
    Safe X.a X.b p.val (fun e => decide (e ∈ Missing.ports X.a X.b (fiber k) p.val))
  endOk : k = r ↔ Missing.ports X.a X.b (fiber k) p.val = ∅
  low : ∀ i ∈ fiber k, i ≠ p.val → (Missing.ports X.a X.b (fiber k) i).card ≤ 1
  alone : ∀ i ∈ fiber k, i ≠ p.val → i ≠ q.val → Missing.ports X.a X.b (fiber k) i = ∅

theorem same_ports (h : Recorded d C) (hw : Written d C X w) (r k : C.Piece) (s : Trio)
    (i : Fin n) :
    let D := localDrop (job d C r) w (name d C k) s
    (Missing.ports (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val) (fiber k) i).card =
      (Missing.ports X.a X.b (fiber k) i).card := by
  intro D
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro e he
  have hh : ((encoding h hw).idx e).val ∉ D := fun hd =>
    (mem_filter.mp he).2.2 (mem_fiber.mpr (localDrop_inside h hw hd).2)
  exact ⟨⟨e,hh⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,rfl⟩

theorem sub_exit (h : Recorded d C) (hw : Written d C X w) (r k : C.Piece) (s : Trio)
    (hc : Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2)
    (hn : 3 ≤ (fiber k).card) (i : ↥(fiber k)) :
    let D := localDrop (job d C r) w (name d C k) s
    let a := fun e : Kept h hw D => X.a e.val
    let b := fun e : Kept h hw D => X.b e.val
    (Missing.inner a b (fiber k) i.val).Nonempty ∧
    (Missing.inner a b (fiber k) i.val).card ≤ 3 := by
  intro D a b
  have he := sub_inner h hw r k s i
  rw [← card_pos,he]
  have hb := (sub_strong h k s).mp hc
  have hi : ∃ j : ↥(fiber k), j ≠ i := by
    by_contra! hh
    have he : fiber k ⊆ {i.val} := fun j hj =>
      mem_singleton.mpr (congrArg Subtype.val (hh ⟨j,hj⟩))
    have := card_le_card he
    rw [card_singleton] at this
    omega
  obtain ⟨j,hj⟩ := hi
  have h₁ := hb {i} i (mem_univ _) (mem_singleton_self _) j (mem_univ _) (mt mem_singleton.mp hj)
  rw [Shore.singleton] at h₁
  exact ⟨by omega,Shore.down ((show Subcubic C.packing from C.subcubic).part _) (sub_le h k s) i⟩

end Poly.Layout.Physical.Remote
