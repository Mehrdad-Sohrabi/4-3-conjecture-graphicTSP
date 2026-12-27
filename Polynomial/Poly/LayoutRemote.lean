import Poly.LayoutTrunk

/-! # Components remaining after removal of the marked trunk -/
namespace Poly.Layout
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def height (w : Wood) (i : ℕ) :=
  (w.2.2.filter fun j => below w j i).length

def remote (vs : List ℕ) (w : Wood) := vs.filter fun i => !(w.2.2.contains i)

def groupAt (A : Rows) (vs : List ℕ) (w : Wood) (i : ℕ) :=
  component A (remote vs w) i

def landing (A : Rows) (vs : List ℕ) (w : Wood) (i x : ℕ) :=
  (remote vs w).filter fun j => (groupAt A vs w i).contains j && (row A x).contains j

def touching (A : Rows) (vs : List ℕ) (w : Wood) (i : ℕ) :=
  w.2.2.filter fun x => !(landing A vs w i x).isEmpty

def deepest (w : Wood) (s : List ℕ) := (s.filter fun x =>
  s.all fun y => !(height w x < height w y)).headD 0

def centerAt (A : Rows) (vs : List ℕ) (w : Wood) (i : ℕ) :=
  let x := deepest w (touching A vs w i)
  (x,(landing A vs w i x).headD 0)

def hubs (A : Rows) (vs : List ℕ) (w : Wood) :=
  (remote vs w).map fun i => (i,centerAt A vs w i)

variable {α : Type} {e : α ↪ List Bool} {w : α → Wood}
    {i x : α → ℕ} {s vs : α → List ℕ} {A : α → Rows}
@[fun_prop] theorem height_time (hw : ComputableInPolyTime w e EW)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun t => height (w t) (i t)) e encUnary := by
  unfold height
  fun_prop

@[fun_prop] theorem remote_time (hv : ComputableInPolyTime vs e EL)
    (hw : ComputableInPolyTime w e EW) :
    ComputableInPolyTime (fun t => remote (vs t) (w t)) e EL := by
  unfold remote EL
  fun_prop

@[fun_prop] theorem landing_time (ha : ComputableInPolyTime A e ER)
    (hv : ComputableInPolyTime vs e EL) (hw : ComputableInPolyTime w e EW)
    (hi : ComputableInPolyTime i e encUnary) (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => landing (A t) (vs t) (w t) (i t) (x t)) e EL := by
  unfold landing groupAt EL
  fun_prop

@[fun_prop] theorem touching_time (ha : ComputableInPolyTime A e ER)
    (hv : ComputableInPolyTime vs e EL) (hw : ComputableInPolyTime w e EW)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun t => touching (A t) (vs t) (w t) (i t)) e EL := by
  unfold touching EL
  fun_prop

@[fun_prop] theorem deepest_time (hw : ComputableInPolyTime w e EW)
    (hs : ComputableInPolyTime s e EL) :
    ComputableInPolyTime (fun t => deepest (w t) (s t)) e encUnary := by
  unfold deepest
  fun_prop

@[fun_prop] theorem centerAt_time (ha : ComputableInPolyTime A e ER)
    (hv : ComputableInPolyTime vs e EL) (hw : ComputableInPolyTime w e EW)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun t => centerAt (A t) (vs t) (w t) (i t)) e EP := by
  unfold centerAt EP
  dsimp only
  fun_prop

@[fun_prop] theorem hubs_time (ha : ComputableInPolyTime A e ER)
    (hv : ComputableInPolyTime vs e EL) (hw : ComputableInPolyTime w e EW) :
    ComputableInPolyTime (fun t => hubs (A t) (vs t) (w t)) e (encList (encPair encUnary EP)) := by
  unfold hubs
  fun_prop

variable {V : Type} {I : V → ℕ} {w : Wood} {T : Links.Tree V} {s : List ℕ}

theorem deepest_spec (w : Wood) (hn : ∃ i, i ∈ s) :
    deepest w s ∈ s ∧ ∀ y ∈ s, height w y ≤ height w (deepest w s) := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image s.toFinset (height w)
    (by obtain ⟨i,hi⟩ := hn;exact ⟨_,List.mem_toFinset.mpr hi⟩)
  have he : deepest w s ∈ s.filter (fun x => s.all fun y => !(height w x < height w y)) :=
    head_witness _ ⟨x,List.mem_filter.mpr ⟨List.mem_toFinset.mp hx,List.all_eq_true.mpr
      (fun j hj => by simpa using hmax _ (List.mem_toFinset.mpr hj))⟩⟩
  obtain ⟨hh,hm⟩ := List.mem_filter.mp he
  exact ⟨hh,fun y hy => by simpa using List.all_eq_true.mp hm y hy⟩

theorem TreeRead.height_drop (h : TreeRead I w T) (x : V) (hx : x ≠ T.root) :
    height w (I (T.parent x)) < height w (I x) := by
  let a := w.2.2.filter fun i => below w i (I (T.parent x))
  let b := w.2.2.filter fun i => below w i (I x)
  have hsub : a.Sublist b := by
    have he : a = b.filter (fun i => below w i (I (T.parent x))) := by
      unfold a b
      rw [List.filter_filter]
      apply List.filter_congr
      intro i hi
      obtain ⟨v,rfl⟩ := (h.names _).mp hi
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,h.under]
      exact ⟨fun hh => ⟨hh,hh.trans (T.parent_step x)⟩,And.left⟩
    rw [he]
    exact List.filter_sublist
  have hn : a ≠ b := by
    intro he
    have hm : I x ∈ a := he.symm ▸ (show I x ∈ b from
      List.mem_filter.mpr ⟨h.named x,(h.under _ _).mpr (T.refl x)⟩)
    exact (T.down _ hx).not_ge ((h.under _ _).mp (List.mem_filter.mp hm).2).depth
  exact lt_of_le_of_ne hsub.length_le (fun he => hn (hsub.eq_of_length he))

def TreeRead.regrade (h : TreeRead I w T) : Links.Tree V :=
  ⟨T.parent,T.root,fun x => height w (I x),T.fixed,h.height_drop⟩

theorem TreeRead.regraded (h : TreeRead I w T) : TreeRead I w h.regrade :=
  ⟨h.inj,h.names,h.bound,h.root,h.par⟩

end Poly.Layout
