import Poly.LayoutBlock

/-! # The retraction of an unreached component onto its central block

For a deleted vertex, search its connected component outside the block.
There is precisely one site in the block adjacent to this component.
-/
namespace Poly.Layout
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def off (s t : List ℕ) := s.filter fun i => !(t.contains i)

def anchors (A : Rows) (s t : List ℕ) (x : ℕ) :=
  t.filter fun y => (component A (off s t) x).any fun j => (row A j).contains y

def retract (A : Rows) (s t : List ℕ) (x : ℕ) :=
  if t.contains x then x else (anchors A s t x).headD x

variable {α : Type} {e : α ↪ List Bool}
    {a : α → Rows} {b c : α → List ℕ} {x : α → ℕ}

@[fun_prop] theorem off_time (hb : ComputableInPolyTime b e EL)
    (hc : ComputableInPolyTime c e EL) :
    ComputableInPolyTime (fun t => off (b t) (c t)) e EL := by
  unfold off EL
  fun_prop

@[fun_prop] theorem anchors_time (ha : ComputableInPolyTime a e ER)
    (hb : ComputableInPolyTime b e EL) (hc : ComputableInPolyTime c e EL)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => anchors (a t) (b t) (c t) (x t)) e EL := by
  unfold anchors EL
  fun_prop

@[fun_prop] theorem retract_time (ha : ComputableInPolyTime a e ER)
    (hb : ComputableInPolyTime b e EL) (hc : ComputableInPolyTime c e EL)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => retract (a t) (b t) (c t) (x t)) e encUnary :=
  ComputableInPolyTime.ite (ComputableInPolyTime.contains hc hx) hx
    (listHeadDWithInput (anchors_time ha hb hc hx) hx)

variable {V E : Type} [Fintype V] [DecidableEq V] {L : Ends V E}
    {I : V → ℕ} {vs s t : List ℕ} {A : Rows} {D : Finset V} {f : V → V}

theorem off_mem {i} : i ∈ off s t ↔ i ∈ s ∧ i ∉ t := by simp [off]

theorem head_witness {α : Type} {s : List α} (i : α) (h : ∃ x, x ∈ s) : s.headD i ∈ s := by
  cases s with
  | nil => simp at h
  | cons => simp

namespace Read
variable (h : Read I vs A (Separation.graph L))
include h

theorem anchor_exists (hc : Ear.Collapse L (decode I s) (decode I t) f)
    (hs : Ear.Cohesive (Separation.graph L) (decode I s))
    {x : V} (hx : I x ∈ s) (hd : I x ∉ t) :
    ∃ y, y ∈ anchors A s t (I x) := by
  let R := component A (off s t) (I x)
  have hfx : I (f x) ∈ t := in_decode.mp (hc.onto _ (in_decode.mpr hx))
  obtain ⟨i,_,hi,j,hj,hj',he⟩ := hs (decode I R)
    ⟨x,in_decode.mpr hx,in_decode.mpr (comp_self (off_mem.mpr ⟨hx,hd⟩))⟩
    ⟨f x,hc.sub (in_decode.mpr hfx),fun hh =>
      (off_mem.mp (component_sub (in_decode.mp hh))).2 hfx⟩
  have hjt : I j ∈ t := by_contra fun hjt => hj' (in_decode.mpr
    (h.component_step (off_mem.mpr ⟨in_decode.mp hj,hjt⟩) he (in_decode.mp hi)))
  exact ⟨_,List.mem_filter.mpr ⟨hjt,List.any_eq_true.mpr
    ⟨_,in_decode.mp hi,List.contains_iff_mem.mpr ((h.adj _ _).mpr he)⟩⟩⟩

theorem retract_eq (hc : Ear.Collapse L (decode I s) (decode I t) f)
    (hs : Ear.Cohesive (Separation.graph L) (decode I s)) (hv : s ⊆ vs) (ht : t ⊆ vs)
    {x : V} (hx : I x ∈ s) : retract A s t (I x) = I (f x) := by
  unfold retract
  split
  · rename_i hx'
    rw [hc.fixes x (in_decode.mpr (List.contains_iff_mem.mp hx'))]
  rename_i hx'
  have hn := h.anchor_exists hc hs hx (mt List.contains_iff_mem.mpr hx')
  obtain ⟨ha,he⟩ := List.mem_filter.mp (head_witness (I x) hn)
  obtain ⟨i,hi,hadj⟩ := List.any_eq_true.mp he
  obtain ⟨u,hu⟩ := (h.names _).mp (hv (off_mem.mp (component_sub hi)).1)
  obtain ⟨v,hv'⟩ := (h.names _).mp (ht ha)
  have hu' : I u ∈ component A (off s t) (I x) := hu.symm ▸ hi
  have hv'' : I v ∈ t := hv'.symm ▸ ha
  have he : (Separation.graph L).Adj u v := (h.adj _ _).mp
    (by rw [hu,hv'];exact List.contains_iff_mem.mp hadj)
  have hsub : off s t ⊆ vs := List.Subset.trans List.filter_sublist.subset hv
  have hf : f u = f x := by
    refine h.propagate hsub (fun w => f w = f x) rfl ?_ hu'
    intro i hi j hj he hf
    obtain ⟨hi',hi''⟩ := off_mem.mp (in_decode.mp hi)
    have hj' := (off_mem.mp (in_decode.mp hj)).1
    have h1 : f i = f j := by_contra fun hn => hi'' (in_decode.mp
      (hc.common i (in_decode.mpr hi') j (in_decode.mpr hj') he hn))
    exact h1.symm.trans hf
  have hu'' := off_mem.mp (component_sub hu')
  have hvf : f u = f v := by_contra fun hn => hu''.2 (in_decode.mp
    (hc.common u (in_decode.mpr hu''.1) v (hc.sub (in_decode.mpr hv'')) he hn))
  rw [hc.fixes _ (in_decode.mpr hv'')] at hvf
  exact hv'.symm.trans (congrArg I (hvf.symm.trans hf))

theorem central_spec (hv : s ⊆ vs) (hs : Ear.Cohesive (Separation.graph L) (decode I s))
    (hb : ∃ u ∈ decode I s, ∃ v ∉ decode I s, (Separation.graph L).Adj u v) :
    let t := central A vs s
    ∃ f, Ear.Block L (decode I s) (decode I t) f ∧
      ∀ x ∈ decode I s, retract A s t (I x) = I (f x) := by
  obtain ⟨D,f,hf⟩ := Ear.block L (decode I s)
  have he := h.central_eq hf hv hs hb
  subst D
  exact ⟨f,hf,fun _ hx => h.retract_eq hf.toCollapse hs hv
    (List.Subset.trans List.filter_sublist.subset hv) (in_decode.mp hx)⟩

end Read
end Poly.Layout
