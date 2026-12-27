import Poly.MarkPermit

/-! # Soundness and completeness of the open-source test -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o r i j x : C.Piece} {s t : List ℕ} {f : Frame} {q : Result}

variable {W J : Type} [Fintype W] [Fintype J] {P : Dispatch.PlanFor hint d C o r q.1}
  {Y : Ear.Layer.Frame P W J} {e : Edge C.packing G}

open Gap.Ear.Sprout
variable {K D U A : Finset C.Piece} {F B : Finset (Edge C.packing G)}
    {g k : C.Piece → ℕ} {l m : Table} {y : C.Piece}


theorem clear_iff (h : Recorded d C) (hc : Encodes d q Y) (R : Represents d C F g l) :
    clear (startTable d q) l (name d C i) ↔ Open C.exterior Y.labels F g i := by
  have test (u : Edge C.packing G) (a b : C.Piece) :
      let v := record d C u a b
      (v.2.2 != name d C i && (v.2.1 != name d C i ||
        ((startTable d q).map Prod.fst).contains v.1)) ↔
        b ≠ i ∧ (a = i → u ∈ Y.labels) := by
    simp only [record,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,(name_inj h).ne_iff,
      List.contains_iff_mem,base_keys h hc,ne_eq,imp_iff_not_or]
  rw [clear,List.all_eq_true]
  constructor
  · intro hh
    constructor
    · intro u hu v hj hl
      exact ((test u v i).mp (hh _ ((R.leads h).mpr ⟨hu,hj,hl⟩))).1 rfl
    rintro u hu ⟨v,hj,hl⟩
    exact ((test u i v).mp (hh _ ((R.leads h).mpr ⟨hu,hj,hl⟩))).2 rfl
  rintro ⟨hs,ha⟩ v hv
  obtain ⟨u,hu,a,b,hj,hl,rfl⟩ := (R _).mp hv
  apply (test u a b).mpr
  constructor
  · rintro rfl
    exact hs u hu a hj hl
  rintro rfl
  exact ha u hu ⟨_,hj,hl⟩

theorem eligible_iff (h : Recorded d C) (hc : Encodes d q Y) (R : Represents d C F g l) :
    eligible d q l (record d C e i x) ↔ i ∈ Y.used ∧ Open C.exterior Y.labels F g i ∧
      e ∉ Y.labels ∧ permit Y (numbering d C) (Ear.Wiring.canExtend C) i e ∧
      (x ∈ partSet d C q.1.2.1 ∨ x ∉ partSet d C q.1.1) := by
  simp only [eligible,record,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,List.contains_iff_mem,clear_iff h hc R,base_starts h hc,
    allowed_iff h hc,and_assoc,partSet,in_decode]
  simp [base_keys h hc]

theorem eligible_mono {z : Link} (hl : l ⊆ m) (hm : eligible d q m z) :
    eligible d q l z := by
  simp only [eligible,Bool.and_eq_true,clear,List.all_eq_true] at hm ⊢
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := hm
  exact ⟨⟨⟨⟨ha,fun v hv => hb v (hl hv)⟩,hc⟩,hd⟩,he⟩

end Poly.Layout.Mark
