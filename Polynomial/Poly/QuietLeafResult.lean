import Poly.QuietLeafEntry

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block Gap.Slots
variable {p q : ↥(fiber k)}
open Gap.Source
variable {Z : Finset (Fin n)} {x y : ↥Z} {i j : X.Wire} {s : Sheet}

variable {c a : ↥(fiber k)} {Y : Finset ↥(fiber k)}

theorem leaf_sheet_at (h : Recorded d C) (hw : Written d C X w)
    (hquiet : ∀ i ∈ Y, ¬ X.Active k i.val)
    (hL : Leaf (Contraction.inside k) q c a Y)
    (hs : Shore.d (Contraction.inside k) (insert q Y) = 2)
    (hh : ∀ {m : ℕ} (e : Fin m ≃ ↥(fiber k)) {A : Trim.Rows},
      Trim.Codes A ((Contraction.inside k).comap e) →
      Detached.Realized e (Contraction.inside k) (insert q Y) (Detached.list A)) :
    ∃ (x y : ↥(zone (insert q Y))) (i j : X.Wire) (s : Sheet),
      s ∈ leafSheets (graphInput G,d) w (name d C k) ∧
      LeafSheetSpec h hw k (zone (insert q Y)) x y i j s ∧ x.val = a.val ∧ y.val = q.val ∧
      ((X.a i = c.val ∧ X.b i = a.val) ∨ (X.a i = a.val ∧ X.b i = c.val)) ∧
      ∃ t : ↥(fiber k), t ∉ insert q Y ∧
        ((X.a j = q.val ∧ X.b j = t.val) ∨ (X.a j = t.val ∧ X.b j = q.val)) := by
  let V := vertices d (name d C k)
  let A := Seam.induced (packing d) V
  have hv : Seam.Located (Equiv.refl (Fin n)) (fiber k) V := locate_station (room_inside h k)
  have hc : Codes A ((Contraction.inside k).comap hv.chart) :=
    hv.codes (show Codes (packing d) (C.packing.comap (Equiv.refl (Fin n))) from packing_codes h)
  let W := insert q Y
  obtain ⟨l,m,u,v,hne,hu,hv',hl,hm,z,hz,h₁,t,ht⟩ := hh hv.chart hc
  have tk : Patches.Ticket hv.chart (Contraction.inside k) A W l m z.2.1 z.2.2 :=
    ⟨t,ht,fun d => List.mem_flatMap.mpr
      ⟨z,hz,by cases d <;> simp [Patches.picks,Patches.select]⟩⟩
  obtain ⟨i,j,hi,hj,ht₁,ht₂⟩ := leaf_from_entry (z:=z) hv tk h hw hs hne hu hv' hl hm h₁
  let F := sheet (Physical.graph (graphInput G,d) w.1) V z
  have hF : F ∈ sheets (graphInput G,d) w (name d C k) :=
    List.mem_map.mpr ⟨z,hz,rfl⟩
  have hq (i : Fin n) (hi : i ∈ zone W) (hne : i ≠ q.val) : ¬X.Active k i := by
    obtain ⟨o,ho,rfl⟩ := mem_image.mp hi
    exact hquiet o ((mem_insert.mp ho).resolve_left (mt (congrArg Subtype.val) hne))
  have only {r : ↥(fiber k)} {d : ↥W} (hr : r ∉ W)
      (hd : (Contraction.inside k).Adj r d.val) (he : d.val ≠ q) : r = c ∧ d.val = a :=
    hL.only r (fun h => hr (mem_insert_of_mem h)) (fun h => hr (mem_insert.mpr (.inl h)))
      _ ((mem_insert.mp d.property).resolve_left he) hd
  by_cases he : m.val = q
  · obtain ⟨hu',hl'⟩ := only hu hl (fun hx => hne (Subtype.ext (hx.trans he.symm)))
    rw [hu',hl'] at hi
    rw [he] at hj
    refine ⟨_,_,i,j,F,List.mem_append.mpr (.inl hF),ht₁ ?_,congrArg Subtype.val hl',
      congrArg Subtype.val he,equal_sorted hi,v,hv',?_⟩
    · rw [he]
      exact hq
    rw [sorted_comm] at hj
    exact equal_sorted hj
  obtain ⟨hv'',hm'⟩ := only hv' hm he
  have he' : l.val = q := by
    by_contra hn
    exact hne (Subtype.ext ((only hu hl hn).2.trans hm'.symm))
  rw [hv'',hm'] at hj
  rw [he'] at hi
  refine ⟨_,_,j,i,swapSheet F,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hF,rfl⟩)),
    ht₂ ?_,congrArg Subtype.val hm',congrArg Subtype.val he',equal_sorted hj,u,hu,?_⟩
  · rw [he']
    exact hq
  rw [sorted_comm] at hi
  exact equal_sorted hi

theorem leaf_sheet (h : Recorded d C) (hw : Written d C X w) (hl : RedLeaf X k p q) :
    ∃ (c a : ↥(fiber k)) (Y : Finset ↥(fiber k)), RedCandidate X k p q c ∧ p ∉ Y ∧
      Gap.Source.Leaf (Contraction.inside k) q c a Y ∧
    ∃ (x y : ↥(zone (insert q Y))) (i j : X.Wire) (s : Sheet),
      s ∈ leafSheets (graphInput G,d) w (name d C k) ∧
      LeafSheetSpec h hw k (zone (insert q Y)) x y i j s ∧ x.val = a.val ∧ y.val = q.val ∧
      ((X.a i = c.val ∧ X.b i = a.val) ∨ (X.a i = a.val ∧ X.b i = c.val)) ∧
      ∃ t : ↥(fiber k), t ∉ insert q Y ∧
        ((X.a j = q.val ∧ X.b j = t.val) ∨ (X.a j = t.val ∧ X.b j = q.val)) := by
  obtain ⟨c,a,Y,hc,hp,hq,hL,hs,hh⟩ := hl
  exact ⟨c,a,Y,hc,hp,hL,leaf_sheet_at h hw hq hL hs hh⟩

end Poly.Layout.Physical.Remote
