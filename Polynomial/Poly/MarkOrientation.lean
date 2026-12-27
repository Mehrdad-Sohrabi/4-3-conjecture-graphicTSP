import Poly.MarkRegister
import Poly.MarkOrders

/-! # Directing the interior by computed bipolar numbering

The argument follows Missing.rank_internal, using the ranks on the
physical tape to orient every edge of the induced piece. -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a b : E → Fin n}
    {G : MGraph} {v i j : Fin n} {e f : E} {U : Finset E} {s : List ℕ} {r : Rows}

open Poly.Outer.Direct
variable {S R H : Finset (Fin n)} {P : Fin n → Finset E} {A B : E → Fin n}
    {M : SimpleGraph (Fin n)} {rank : Fin n → ℕ}


def Names (s : List ℕ) (S : Finset (Fin n)) :=
  ∀ k, k ∈ s ↔ ∃ v ∈ S, v.val = k

theorem Names.mem (hs : Names s S) : v.val ∈ s ↔ v ∈ S := by
  rw [hs]
  simp only [Fin.val_inj,exists_eq_right]

namespace Tape
variable (D : Tape a b G)
include D
omit [Fintype E] [DecidableEq E] in
theorem induced_read (hs : Names s S) :
    Read (fun i => i.val.val) s (adjacency G) (Separation.graph (induced a b S)) := by
  refine ⟨Fin.val_injective.comp Subtype.val_injective,?_,?_⟩
  · intro i
    simp [hs i,Subtype.exists]
  intro x y
  rw [D.reads.adj x.val y.val]
  constructor
  · rintro ⟨hne,e,hj⟩
    have ha : a e ∈ S ∧ b e ∈ S := by
      have hx := x.property
      have hy := y.property
      simp only [Ends.joins,asEnds] at hj
      grind
    exact ⟨fun h => hne (congrArg Subtype.val h),⟨e,ha⟩,by
      simpa only [Ends.joins,induced,Subtype.ext_iff,asEnds] using hj⟩
  rintro ⟨hne,e,hj⟩
  exact ⟨fun h => hne (Subtype.ext h),e.val,by
    simpa only [Ends.joins,induced,Subtype.ext_iff,asEnds] using hj⟩

omit [DecidableEq E] in
theorem oriented {l : List ℕ} {s t : Fin n} (hname : Names l S)
    (hn : Separation.Nonseparable (induced a b S))
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) :
    let f := fun i : Fin n => number G l (s.val,t.val) i.val
    ∃ (A B : E → Fin n), Flip a b A B S ∧
      (∀ e, A e ∈ S → B e ∈ S → f (B e) < f (A e)) ∧
      exits A t = ports a b S t ∧
      (∀ v ∈ S, v ≠ t → ∃ e ∈ exits A v, B e ∈ S) ∧
      (∀ v ∈ S, v ≠ t → v ≠ s → ∃ e ∈ Missing.inner A B S v, B e = v) := by
  let f (i : Fin n) := number G l (s.val,t.val) i.val
  let g (i : ↥S) := f i.val
  let u : ↥S := ⟨s,hs⟩
  let w : ↥S := ⟨t,ht⟩
  obtain ⟨_,hg',down,up⟩ := Bipolar.bipolar (D.induced_read hname) hn.noCut hn.connected
    (show u ≠ w from fun he => hst (congrArg Subtype.val he))
  let rev (e : E) := a e ∈ S ∧ b e ∈ S ∧ f (a e) < f (b e)
  let A (e : E) := if rev e then b e else a e
  let B (e : E) := if rev e then a e else b e
  have hflip : Flip a b A B S := by
    intro e
    unfold A B rev
    split_ifs <;> grind
  have hd' (e) (he : A e ∈ S) (hf : B e ∈ S) : f (B e) < f (A e) := by
    have h := hflip e
    have ha : a e ∈ S := by grind
    have hb : b e ∈ S := by grind
    have hne : f (a e) ≠ f (b e) := by

      exact hg'.ne (a₁:=⟨a e,ha⟩) (a₂:=⟨b e,hb⟩) (fun he => D.ne e (congrArg Subtype.val he))
    unfold A B rev
    split_ifs <;> grind
  have wedge (i j : ↥S)
      (h : ∃ e, (induced a b S).joins e i j) (hlt : g j < g i) :
      ∃ e, A e = i.val ∧ B e = j.val := by
    obtain ⟨e,he⟩ := h
    have hj : (a e.val = i.val ∧ b e.val = j.val) ∨
        (a e.val = j.val ∧ b e.val = i.val) := by
      simpa [Ends.joins,induced,Subtype.ext_iff] using he
    change f j.val < f i.val at hlt
    refine ⟨e.val,?_⟩
    have hi := i.property
    have hj' := j.property
    unfold A B rev
    split_ifs <;> grind
  have sink (i : Fin n) (hi : i ∈ S) : f t ≤ f i := by
    obtain ⟨j,hj,hmin⟩ := exists_min_image S f ⟨t,ht⟩
    have he : j = t := by
      by_contra hne
      obtain ⟨k,_,hk⟩ := down ⟨j,hj⟩ (fun he => hne (congrArg Subtype.val he))
      change f k.val < f j at hk
      exact hk.not_ge (hmin _ k.property)
    subst j
    exact hmin _ hi
  have eq : exits A t = univ.filter (fun e => a e = t ∧ b e ∉ S) := by
    ext e
    simp only [exits,mem_filter,mem_univ,true_and]
    have h := hflip e
    constructor
    · intro he
      have hne : B e ∉ S := by
        intro hx
        have := hd' _ (he.symm ▸ ht) hx
        rw [he] at this
        exact this.not_ge (sink _ hx)
      grind
    · grind
  refine ⟨A,B,hflip,hd',eq,?_,?_⟩
  · intro v hv hvt
    obtain ⟨j,hj,hlt⟩ := down ⟨v,hv⟩ (fun h => hvt (congrArg Subtype.val h))
    obtain ⟨e,he,he'⟩ := wedge _ _ hj.2 hlt
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,he'.symm ▸ j.property⟩
  · intro v hv hvt hvs
    obtain ⟨j,hj,hlt⟩ := up ⟨v,hv⟩ (fun h => hvs (congrArg Subtype.val h))
    obtain ⟨d,hd⟩ := hj.2
    obtain ⟨e,he,hb⟩ := wedge j ⟨v,hv⟩ ⟨d,Or.symm hd⟩ hlt
    exact ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inr hb⟩,
      he.symm ▸ j.property,show B e ∈ S by rw [hb]; exact hv⟩,hb⟩

end Tape
end Poly.Layout.Mandate
