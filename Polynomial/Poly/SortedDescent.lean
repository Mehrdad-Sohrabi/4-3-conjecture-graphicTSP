import Poly.SortedIndex
import Poly.SortedFlip

/-! # Reading all internal switch lists from an undirected encoding -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Missing Gap.Accounts
open Poly.Outer.Direct Poly.Layout Poly.Repair
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
    {d : Trim.Record} {H : MGraph} {z : Outer.Encoding (first X) (second X) H}

theorem order_independent (X : Wiring C.packing G) :
    SameEdges X.a X.b (first X) (second X) := sides X

theorem site_inside (h : Trim.Recorded d C) (hz : ∀ i, z.name i = i.val)
    (k : C.Piece) (e : X.Wire) : Outer.Direct.internal d H (Layout.name d C k) (z.idx e).val ↔
    X.a e ∈ fiber k ∧ X.b e ∈ fiber k := by
  simp only [Outer.Direct.internal,H.endsN_eq (z.idx e).isLt,z.ends,hz,← name_owner h,Bool.and_eq_true,
    beq_iff_eq,(name_inj h).eq_iff,mem_fiber]
  rcases sides X e with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
  · rfl
  exact and_comm

theorem family_key (d : Trim.Record) (X : Wiring C.packing G) (U : List ℕ) (e : X.Wire) :
    family d X U e =
      if name d C (C.owner (first X e)) ∈ U ∧
        (X.a e ∈ fiber (C.owner (first X e)) ∧ X.b e ∈ fiber (C.owner (first X e))) then
        internals X.a X.b (fiber (C.owner (first X e))) else ∅ := by
  simp only [family,mem_fiber]
  change (if name d C (C.owner (X.a e)) ∈ U ∧ C.owner (X.b e) = C.owner (X.a e) then
    _ else _) = (if _ ∧ (C.owner (X.a e) = _ ∧ C.owner (X.b e) = _) then _ else _)
  rcases sides X e with ⟨ha,_⟩|⟨ha,_⟩
  · rw [ha];simp
  rw [ha]
  by_cases hs : C.owner (X.b e) = C.owner (X.a e)
  · simp [hs]
  simp [hs,Ne.symm hs]

theorem descent (h : Trim.Recorded d C) (hz : ∀ i, z.name i = i.val) (U : List ℕ) :
    Descent z (table d H U) (family d X U) := by
  have hm (k : C.Piece) (j : ℕ) :
      j ∈ (Outer.indices H).filter (Outer.Direct.internal d H (Layout.name d C k)) ↔
      ∃ f ∈ internals X.a X.b (fiber k), (z.idx f).val = j := by
    simp only [List.mem_filter,Outer.indices,List.mem_range]
    constructor
    · rintro ⟨hj,hh⟩
      obtain ⟨f,hf⟩ := z.idx.surjective ⟨j,hj⟩
      have he : (z.idx f).val = j := congrArg Fin.val hf
      exact ⟨f,mem_filter.mpr ⟨mem_univ _,(site_inside h hz k f).mp (he.symm ▸ hh)⟩,he⟩
    rintro ⟨f,hf,rfl⟩
    exact ⟨(z.idx f).isLt,(site_inside h hz k f).mpr (mem_filter.mp hf).2⟩
  constructor
  · intro e
    rw [group_get]
    unfold group
    dsimp only
    split
    · exact List.nodup_range.filter _
    simp
  intro e j
  rw [group_get]
  rw [family_key]
  simp only [group,H.endsN_eq (z.idx e).isLt,z.ends,hz,← name_owner h,
    Bool.and_eq_true,List.contains_iff_mem,site_inside h hz]
  split
  · exact hm _ _
  simp

end Poly.Layout.Physical
