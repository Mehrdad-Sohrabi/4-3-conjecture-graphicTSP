import Poly.MarkPhysical

/-! # A rooted growth tree after deleting one source

The two copies of the boundary vertex remain. Following parents avoids the
source and eventually reaches one copy or an already selected member. -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o r i j x : C.Piece} {s t : List ℕ} {f : Frame} {q : Result}


def detached (q : Result) (i : ℕ) : Growth.Data :=
  ((frameRows q,[],0),avoid (frameNames q) (i+2))

def onward (d : Record) (q : Result) (i x : ℕ) :=
  arc d q (x+2,Growth.parent (detached q i) (x+2))

def height (q : Result) (i x : ℕ) := Growth.rank (detached q i) (x+2)

section
variable {α : Type} {E : α ↪ List Bool} {a : α → Record} {b : α → Result} {i x : α → ℕ}

@[fun_prop] theorem detached_time (hq : ComputableInPolyTime b E EX) (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun t => detached (b t) (i t)) E Growth.ED := by
  unfold detached Growth.ED Growth.EB frameNames frameRows
  fun_prop

@[fun_prop] theorem onward_time (hd : ComputableInPolyTime a E ERecord) (hq : ComputableInPolyTime b E EX)
    (hi : ComputableInPolyTime i E encUnary) (hx : ComputableInPolyTime x E encUnary) :
    ComputableInPolyTime (fun t => onward (a t) (b t) (i t) (x t)) E (encPair EP EP) := by
  unfold onward EP
  fun_prop
end

noncomputable section

theorem detached_conn {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (hh : TwoConnected H) {i r : V} (hr : r ≠ i) :
    (H.comap (Subtype.val : {v // v ≠ i} → V)).Connected := by
  let T := H.comap (Subtype.val : {v // v ≠ i} → V)
  have : Nonempty {v // v ≠ i} := ⟨⟨r,hr⟩⟩
  refine ⟨?_⟩
  intro u v
  let S := univ.filter fun w : V => ∃ h : w ≠ i, T.Reachable u ⟨w,h⟩
  have hu : u.val ∈ S := mem_filter.mpr ⟨mem_univ _,u.property,.rfl⟩
  by_contra hn
  have hv : v.val ∉ S := fun hm => hn (mem_filter.mp hm).2.choose_spec
  obtain ⟨a,ha,b,hb,hb',hab⟩ := hh i S (by simp [S]) ⟨_,hu⟩ ⟨_,hv,v.property⟩
  obtain ⟨ha',hh'⟩ := (mem_filter.mp ha).2
  have he : T.Adj ⟨a,ha'⟩ ⟨b,hb'⟩ := hab
  exact hb (mem_filter.mpr ⟨mem_univ _,hb',hh'.trans he.reachable⟩)

theorem detached_fit {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {I : V → ℕ} {s : List ℕ} {A : Rows} {i r : V} (hd : Read I s A H)
    (hh : TwoConnected H) (hr : r ≠ i) (hz : I r = 0) :
    Growth.Fits (fun z => I z.val) (H.comap (Subtype.val : {v // v ≠ i} → V)) ⊥
      ⟨r,hr⟩ ((A,[],0),avoid s (I i)) := by
  have hi : Function.Injective (fun z : {v // v ≠ i} => I z.val) :=
    hd.inj.comp Subtype.val_injective
  have names (x) : x ∈ avoid s (I i) ↔ ∃ z : {v // v ≠ i}, I z.val = x := by
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := (hd.names x).mp (List.filter_sublist.subset hx)
      exact ⟨⟨y,(fun h => (bne_iff_ne.mp (List.mem_filter.mp hx).2) (congrArg I h))⟩,rfl⟩
    rintro ⟨y,rfl⟩
    exact List.mem_filter.mpr ⟨hd.named _,bne_iff_ne.mpr (hd.inj.ne y.property)⟩
  refine ⟨⟨hi,names,fun u v => hd.adj u.val v.val⟩,⟨hi,names,?_⟩,hz,bot_le,detached_conn hh hr,barren⟩
  intro u v
  change I v.val ∈ row [] (I u.val) ↔ False
  simp [row]

theorem physical_step {u : Edges d C s t} {w : Points d C t} {x : ↥(partSet d C t)}
    (hj : (Dispatch.split hint d C s t).joins (some u) (Ear.Layer.node x) w) :
    ∃ y, C.exterior.joins u.val x.val y ∧
      (y ∉ partSet d C s ∨ ∃ hy : y ∈ partSet d C t, w = Ear.Layer.node ⟨y,hy⟩) := by
  let loc := Ear.Layer.point C.exterior (partSet d C s) (partSet d C t) (Dispatch.divide hint d G C s) u
  have hv (v) : (loc v).getD none = Ear.view (partSet d C t) v := Ear.Layer.movement _ u v
  have eq (v) (he : loc v = Ear.Layer.node x) : v = x.val :=
    Ear.view_some.mp ((hv v).symm.trans (congrArg (fun z : Points d C t => z.getD none) he))
  have good (v) (he : loc v = w) (hk : v ∈ partSet d C s → v ∈ partSet d C t) :
      v ∉ partSet d C s ∨ ∃ hy : v ∈ partSet d C t, w = Ear.Layer.node ⟨v,hy⟩ := by
    apply or_iff_not_imp_left.mpr
    intro hs
    have ht := hk (not_not.mp hs)
    exact ⟨ht,he.symm.trans (by simp [loc,Ear.Layer.point,Separation.move,ht,Ear.Layer.node])⟩
  rcases hj with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨_,.inl ⟨eq _ ha,rfl⟩,good _ hb u.property.2.2⟩
  exact ⟨_,.inr ⟨rfl,eq _ hb⟩,good _ ha u.property.2.1⟩

set_option maxHeartbeats 1000000 in
theorem onward_spec (h : Recorded d C) (hf : Dispatch.Framed hint d C o j s q.1)
    (he : q.2.1 = name d C r) (hi : i ∈ partSet d C q.1.2.1)
    (hx : x ∈ partSet d C q.1.2.1) (hn : x ≠ i) :
    ∃ e y, C.exterior.joins e x y ∧
      onward d q (name d C i) (name d C x) = record d C e x y ∧
      (y ∉ partSet d C q.1.1 ∨
        y ∈ partSet d C q.1.2.1 ∧ y ≠ i ∧
        height q (name d C i) (name d C y) < height q (name d C i) (name d C x)) := by
  let a : Points d C q.1.2.1 := Ear.Layer.node ⟨i,hi⟩
  let b : Points d C q.1.2.1 := Ear.Layer.node ⟨x,hx⟩
  have hba : b ≠ a := by simp [b,a,Ear.Layer.node,hn]
  have fit := detached_fit (i:=a) (r:=some none) hf.rows hf.linked.noCut (by simp [a,Ear.Layer.node]) rfl
  obtain ⟨w,hw,ha,hl,_⟩ := fit.back (x:=⟨b,hba⟩) (by simp [b,Ear.Layer.node])
  obtain ⟨u,hu,_⟩ := Dispatch.prefer_spec (hint:=hint) h q.1.1 r b w.val
  obtain ⟨hu,hkey⟩ := hu ha
  cases u with
  | none =>
    change ((some none : Points d C q.1.2.1) = b ∧ _ ) ∨ (_ ∧ (none : Points d C q.1.2.1) = b) at hu
    simp [b,Ear.Layer.node] at hu
  | some u =>
    obtain ⟨y,hj,hy⟩ := physical_step hu
    refine ⟨u.val,y,hj,?_,?_⟩
    · change arc d q (point d C _ b,Growth.parent _ (point d C _ b)) = _
      change point d C q.1.2.1 w.val = Growth.parent (detached q (name d C i)) (point d C q.1.2.1 b) at hw
      rw [←hw]
      unfold arc
      dsimp only
      rw [hf.active,he,hkey]
      change (code u.val,low 0 (name d C x + 2),endName d (low 0 (name d C x + 2)) (code u.val)) = _
      rw [show low 0 (name d C x + 2) = name d C x by simp [low],endName_eq h hj]
      rfl
    rcases hy with hy|⟨hy,hw'⟩
    · exact .inl hy
    refine .inr ⟨hy,?_,?_⟩
    · rintro rfl
      exact w.property hw'
    change Growth.rank (detached q (name d C i)) (point d C q.1.2.1 w.val) < _ at hl
    rw [hw'] at hl
    exact hl

end
end Poly.Layout.Mark
