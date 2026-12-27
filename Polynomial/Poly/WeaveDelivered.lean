import Poly.WeaveFare
import Poly.WeaveHybrid
import Poly.UnlockStation

/-! # Supplying the two-terminal routines from the computed layout -/
namespace Poly.Weave.Hybrid
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts
open Poly.Unlock.Register Poly.Coupling.Physical Gap.Slots Gap.Shore

variable {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)} {v : Fin n}

noncomputable def toll (X : Wiring C.packing G) (P : Fin n → Finset X.Wire)
    (v : Fin n) (k : C.Piece) : ℝ :=
  2*((X.outs k).card : ℝ) + (if v ∉ fiber k ∧ ¬ Held X P k then 2 else 0)

noncomputable def rowAt (G : SimpleGraph (Fin n)) (d : Record) (w : Solution)
    (v : Fin n) (l : Coupling.Law (List Bool)) (i : Idx l) :=
  shared ((graphInput G,d),v.val) w (state l i)

theorem released (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Outer.Bundled (encoding h hw) P l) (t : Trio) :
    let u := install (graphInput G,d) w (name d C k) t
    let r := rowAt G d w v l
    (∀ i, Permitted G (fiber k) v X.level (r i) u) ∧
      ∑ i, weight l i * (3 * ((pay (r i) u).length : ℝ)) ≤ toll X P v k := by
  intro u r
  have hx (i) : Tracks X (fun e => (encoding h hw).row l i (.inr e)) (r i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  constructor
  · intro i
    refine permit (hx i) rfl (room_inside h k) (ho k) ?_
    by_cases hv : v ∈ fiber k
    · exact .inl hv
    exact .inr (first_exit h hw ho (card_pos.mp (by rw [out_card];exact (he hv).2)))
  exact fare (u:=u) (r:=r) ((order_independent X).symm.law hz.accounts)
    hz.hits hx (fun _ => rfl) (vertex_spec h k).2 he

def PairState (k : C.Piece) (d : Record) (w : Solution)
    (v : Fin n) (l : Coupling.Law (List Bool)) (a b : ↥(fiber k)) :=
  ∃ s : Idx l → Bool,
    (∑ i, if s i then weight l i else 0) = 2/3 ∧
    ∀ i, ∀ y ∈ fiber k, Even (twoNeed
      (install (graphInput G,d) w (name d C k) (a.val.val,b.val.val,a.val.val))
      (s i) y.val + exitsAt (rowAt G d w v l i).2.2 y.val)

variable {a b : ↥(fiber k)}
theorem strict_pair (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Outer.Bundled (encoding h hw) P l) (hn : a ≠ b)
    (hs : PairState (C:=C) k d w v l a b)
    (ht : Unlock.Seam.Serves (Contraction.inside k) a b) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 6 + toll X P v k) := by
  obtain ⟨s,hm,hp⟩ := hs
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := released h hw ho he hz t
  apply Earns.registered_pair (a:=a) (b:=b) h
  exact earns (u:=install (graphInput G,d) w (name d C k) t) (r:=rowAt G d w v l)
    (room_inside h k) hu (room_full h k) (packing_codes h) rfl rfl hn ht
    hz.accounts.prob s hm hp hf

theorem weak_pair (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Outer.Bundled (encoding h hw) P l) (hn : a ≠ b)
    (hs : PairState (C:=C) k d w v l a b)
    (hg : ConnectedOn (Contraction.inside k) univ 2) (hd : Subcubic (Contraction.inside k))
    (h₂ : (Slots.neigh (Contraction.inside k) a).card = 2) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 4 + toll X P v k) := by
  obtain ⟨s,hm,hp⟩ := hs
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := released h hw ho he hz t
  apply Earns.registered_choice (a:=a) (b:=b) (f:=Unlock.Basic.weak) h (.inr (.inl rfl))
  exact earns_weak (u:=install (graphInput G,d) w (name d C k) t) (r:=rowAt G d w v l)
    (room_inside h k) hu (room_full h k) (packing_codes h) rfl rfl hn hg hd h₂
    hz.accounts.prob s hm hp hf

end Poly.Weave.Hybrid
