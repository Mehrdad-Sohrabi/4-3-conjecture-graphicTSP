import Poly.MarkExpand

/-! # Recovering direct links and their physical incidence keys. -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}
    {a : Rows} {d : T.KeptV D}
variable {h : Carved I vs A G w T D} {H : (T.pieces D G site).Centers h.trunk.regrade}
    {C : Coupon h H d} {l : Slate}

theorem Elected.forth (he : Elected h H C l) (e : ↥C.chosen) :
    ∃ b, ((h.link H e.val).1,b) ∈ l ∧
      C.tail e = Ballot.tail H.ends e.val b ∧ C.head e = Ballot.head H.ends e.val b := by
  rcases C.joins e with ⟨ht,hh⟩|⟨ht,hh⟩
  · exact ⟨true,(he _ _).mpr ⟨e,rfl,ht.symm,hh.symm⟩,ht.symm,hh.symm⟩
  exact ⟨false,(he _ _).mpr ⟨e,rfl,hh.symm,ht.symm⟩,hh.symm,ht.symm⟩

theorem Elected.marked (_he : Elected h H C l) (e : ↥C.chosen) (b : Bool) :
    (onTree (A,vs,w,l) ((h.link H e.val).1,b) ↔ Pieces.real C e) := by
  change w.2.2.contains (I (h.tip H e.val)) ↔ ∃ z, e.val = Sum.inl z
  cases hz : e.val with
  | inl z => exact iff_of_true (h.pinned z.val.2) ⟨_,rfl⟩
  | inr z =>
    obtain ⟨hu,_⟩ := z.property.1
    exact iff_of_false (h.absent ⟨z.val.2.2,hu⟩) (by simp)

def core (h : Carved I vs A G w T D) (H : (T.pieces D G site).Centers h.trunk.regrade)
    {d : T.KeptV D} (C : Coupon h H d) :=
  h.trunk.regrade.Branch ⊕ C.RealLink (Pieces.real C)

theorem Elected.direct (he : Elected h H C l) (z : Pair) :
    z ∈ straight (A,vs,w,l) ↔ ∃ e : C.RealLink (Pieces.real C),
      (I (C.tail e.val).val,I (C.head e.val).val) = z := by
  constructor
  · rintro hz
    obtain ⟨⟨p,b⟩,hm,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hl,hk⟩ := List.mem_filter.mp hm
    obtain ⟨e,rfl,ht,hh⟩ := (he _ _).mp hl
    have hreal := (he.marked e b).mp hk
    refine ⟨⟨e,hreal⟩,?_⟩
    obtain ⟨q,hq⟩ := hreal
    change (I (C.tail e).val,I (C.head e).val) = _
    rw [ht,hh,hq]
    cases b <;> rfl
  rintro ⟨e,rfl⟩
  obtain ⟨b,hb,ht,hh⟩ := he.forth e.val
  refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hb,(he.marked _ b).mpr e.property⟩,?_⟩
  obtain ⟨q,hq⟩ := e.property
  rw [ht,hh,hq]
  cases b <;> rfl

theorem Elected.core_mem (he : Elected h H C l) (z : Pair) :
    z ∈ treeArcs w ++ straight (A,vs,w,l) ↔
      ∃ e : core h H C, (I (Choice.coreTail h.trunk.regrade C (Pieces.real C) e).val,
        I (Choice.coreHead h.trunk.regrade C (Pieces.real C) e).val) = z := by
  rw [List.mem_append,he.direct]
  constructor
  · rintro (ht|⟨e,rfl⟩)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      obtain ⟨v,rfl⟩ := (h.trunk.names _).mp (List.mem_filter.mp hi).1
      refine ⟨.inl ⟨v,(others h.trunk.regraded _).mp hi⟩,?_⟩
      exact Prod.ext rfl (h.trunk.parent v).symm
    exact ⟨.inr e,rfl⟩
  rintro ⟨e,rfl⟩
  cases e with
  | inl v =>
    exact .inl (List.mem_map.mpr ⟨_,(others h.trunk.regraded _).mpr v.property,
      Prod.ext rfl (h.trunk.parent v.val)⟩)
  | inr e => exact .inr ⟨e,rfl⟩

abbrev Spoke (C : Coupon h H d) := C.Virtual (Pieces.real C)

theorem witness (C : Coupon h H d) (f : Spoke C) : f.val.val = .inr (Pieces.label C f) := by
  unfold Pieces.label
  have hh : ∃ p : H.Virtual, f.val.val = Sum.inr p := by
    cases he : f.val.val with
    | inl p => exact (f.property ⟨p,he⟩).elim
    | inr p => exact ⟨p,rfl⟩
  exact hh.choose_spec

theorem in_order (C : Coupon h H d) (f : Spoke C) :
    (C.tail f.val = (Pieces.label C f).val.2.1 ∧
      C.head f.val = H.hub ((Pieces.stars C).index f)) ∨
    (C.tail f.val = H.hub ((Pieces.stars C).index f) ∧
      C.head f.val = (Pieces.label C f).val.2.1) := by
  have hj := C.joins f.val
  rw [witness C f] at hj
  exact hj.imp (fun t => ⟨t.1.symm,t.2.symm⟩) (fun t => ⟨t.2.symm,t.1.symm⟩)

theorem center (hc : CentersOK h H) (p : H.Virtual) :
    centerAt A vs w (I p.val.2.2) = (I (H.hub p.val.1).val,I (H.anchor p.val.1)) := by
  obtain ⟨hx,he⟩ := p.property.1
  let x : T.Remote D := ⟨p.val.2.2,hx⟩
  exact (hc x).trans (congrArg (fun i => (I (H.hub i).val,I (H.anchor i))) he)

end Poly.Layout.Mark
