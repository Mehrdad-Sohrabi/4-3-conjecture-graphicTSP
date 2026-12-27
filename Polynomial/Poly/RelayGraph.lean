import Poly.RemoteRunOrient
import Poly.RemoteRunTime
import Poly.EarPayFinal

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

def selected (p : Layout.Input) (w : Solution) :=
  (exterior p).filter fun z => w.1.contains z

def arrow (d : Record) (w : Solution) (z : Layout.Pair) :=
  let a := leader d z.1
  let b := leader d z.2
  if w.2.getD a 0 < w.2.getD b 0 then (b,a) else (a,b)

def quotient (p : Layout.Input) (w : Solution) :=
  rows (order p.2) ((selected p w).map fun z => (z,arrow p.2 w z))

def crosses (p : Layout.Input) (w : Solution) (k : ℕ) :=
  (selected p w).any fun i => (arrow p.2 w i).1 == k &&
    (selected p w).any fun j => (arrow p.2 w j).2 == k &&
      (component (quotient p w) (avoid (pieces p.2) k) (arrow p.2 w i).2).contains (arrow p.2 w j).1

theorem reads_selected (h : Recorded d C) (hw : Written d C X w) (z : Layout.Pair) :
    z ∈ selected (graphInput G,d) w ↔ ∃ i : ↥X.labels, code i.val = z := by
  rw [selected,List.mem_filter,List.contains_iff_mem,in_exterior h]
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    exact ⟨⟨a,(hw.1 _).mpr ha⟩,rfl⟩
  rintro ⟨a,rfl⟩
  exact ⟨⟨_,rfl⟩,(hw.1 _).mp a.property⟩

theorem read_arrow (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (i : ↥X.labels) : arrow d w (code i.val) =
      (name d C (C.owner (X.start i)),name d C (C.owner (X.stop i))) := by
  have hd : X.rank (C.owner (X.stop i)) < X.rank (C.owner (X.start i)) :=
    ho _ (.inr i) (mem_fiber.mpr rfl) (fun hh => X.unequal i (mem_fiber.mp hh).symm)
  rw [hw.2,hw.2,name_owner h,name_owner h] at hd
  rw [← Physical.outside (X:=X) i,name_owner h,name_owner h]
  change arrow d w (sorted (X.start i).val (X.stop i).val) = _
  unfold sorted
  split <;> simp only [arrow,if_pos hd,if_neg hd.not_gt]

end Poly.Layout.Physical.Remote
