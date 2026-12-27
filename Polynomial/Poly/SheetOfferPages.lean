import Poly.SheetCheckQuiet
import Poly.QuietSheetResult
import Poly.DualRunResult
import Poly.TrimBonusOrder
import Poly.PruneBridgeThin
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

theorem bounded_sheet (h : Recorded d C) (hw : Written d C X w) (hs : RedPatch X k p q S) :
    ∃ (x y : ↥(zone S)) (i j : X.Wire) (s : Sheet),
      s ∈ sheets (graphInput G,d) w (name d C k) ∧ SheetSpec h hw k (zone S) x y i j s ∧ ∀ i ∈ s.1.1, i < n := by
  let V := vertices d (name d C k)
  let A := Seam.induced (packing d) V
  have hv : Seam.Located (Equiv.refl (Fin n)) (fiber k) V := locate_station (room_inside h k)
  have hc : Codes A ((Contraction.inside k).comap hv.chart) :=
    hv.codes (show Codes (packing d) (C.packing.comap (Equiv.refl (Fin n))) from packing_codes h)
  obtain ⟨a,b,u,v,hne,hu,hw',ha,hb,z,hz,h₁,t,ht⟩ := hs.2.2.2.2 hv.chart hc
  have tk : Patches.Ticket hv.chart (Contraction.inside k) A S a b z.2.1 z.2.2 :=
    ⟨t,ht,fun c => List.mem_flatMap.mpr
      ⟨z,hz,by cases c <;> simp [Patches.picks,Patches.select]⟩⟩
  obtain ⟨l,m,hm⟩ := sheet_from_entry (z:=z) hv tk h hw hs hne hu hw' ha hb h₁
  refine ⟨_,_,l,m,_,List.mem_map.mpr ⟨z,hz,rfl⟩,hm,?_⟩
  intro i hi
  change i ∈ z.2.1.map (fun a => V.getD a 0) at hi
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  let j : Fin V.length := ⟨a,tk.numbering.bounded _ ha⟩
  have hj : V.getD a 0 = (hv.chart j).val.val := hv.get j
  rw [hj]
  exact (hv.chart j).val.isLt

namespace Offer

def Pages (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) (L : List Sheet) : Prop :=
  (L=[] ∨ (∃ u, L=[u]) ∨ (∃ u v, L=[u,v] ∧ ∀ a ∈ u.1.1, a ∉ v.1.1)) ∧
    ∀ u ∈ L, u ∈ sheets j.1 w i ∧ checkedQuiet j w i D u = true

def SafePatches (h : Recorded d C) (hw : Written d C X w) (p q : ↥(fiber k))
    (D : List ℕ) : Prop :=
  ∀ S, RedPatch X k p q S → ∀ e, X.a e ∈ zone S ∨ X.b e ∈ zone S →
    ((encoding h hw).idx e).val ∉ D

theorem empty (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) : Pages j w i D [] :=
  ⟨.inl rfl,by simp⟩

theorem single (h : Recorded d C) (hw : Written d C X w) (r : C.Piece) (ho : Downward X) (heu : ExitShape X r k p q)
    (hd : SafePatches h hw p q D) (hs : RedPatch X k p q S) :
    ∃ u, Pages (job d C r) w (name d C k) D [u] := by
  obtain ⟨x,y,i,j,u,hu,hz⟩ := quiet_sheet h hw hs
  refine ⟨u,.inr (.inl ⟨_,rfl⟩),?_⟩
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  exact ⟨hu,(checkedQuiet_iff h hw (ho k)).mpr ⟨_,x,y,i,j,hz,hd _ hs,patch_quiet heu hs⟩⟩

theorem one (h : Recorded d C) (hw : Written d C X w) (r : C.Piece) (ho : Downward X) (heu : ExitShape X r k p q)
    (hd : SafePatches h hw p q D)
    (ha : 1 ≤ C.allowance k ∨ ∃ S, RedPatch X k p q S) :
    ∃ L, Pages (job d C r) w (name d C k) D L ∧ 1 ≤ C.allowance k + L.length := by
  rcases ha with ha|⟨U,hu⟩
  · exact ⟨[],empty _ _ _ _,by simpa⟩
  obtain ⟨u,hu'⟩ := single h hw r ho heu hd hu
  exact ⟨[u],hu',by simp⟩

theorem two (h : Recorded d C) (hw : Written d C X w) (r : C.Piece) (ho : Downward X) (heu : ExitShape X r k p q)
    (hd : SafePatches h hw p q D)
    (ha : (1 ≤ C.allowance k ∧ ∃ S, RedPatch X k p q S) ∨
          ∃ S T, Disjoint S T ∧ RedPatch X k p q S ∧ RedPatch X k p q T) :
    ∃ L, Pages (job d C r) w (name d C k) D L ∧ 2 ≤ C.allowance k + L.length := by
  rcases ha with ⟨ha,S,hs⟩|⟨S,T,hdis,hs,ht⟩
  · obtain ⟨u,hu⟩ := single h hw r ho heu hd hs
    exact ⟨[u],hu,Nat.add_le_add_right ha 1⟩
  obtain ⟨x,y,i,j,u,hu,hz,hb⟩ := bounded_sheet h hw hs
  obtain ⟨a,b,l,m,v,hv,hw'⟩ := quiet_sheet h hw ht
  refine ⟨[u,v],⟨.inr (.inr ⟨_,_,rfl,?_⟩),?_⟩,by simp⟩
  · intro t hn hn'
    let g : Fin n := ⟨t,hb t hn⟩
    have he := (hz.verts g).mp hn
    let f : ↥(fiber k) := ⟨g,zone_sub _ he⟩
    exact disjoint_left.mp hdis ((in_zone f).mp he) ((in_zone f).mp ((hw'.verts g).mp hn'))
  intro z hmem
  rcases List.mem_cons.mp hmem with rfl | he
  · exact ⟨hu,(checkedQuiet_iff h hw (ho k)).mpr ⟨_,x,y,i,j,hz,hd _ hs,patch_quiet heu hs⟩⟩
  obtain rfl := List.mem_singleton.mp he
  exact ⟨hv,(checkedQuiet_iff h hw (ho k)).mpr ⟨_,a,b,l,m,hw',hd _ ht,patch_quiet heu ht⟩⟩

end Offer
end Poly.Layout.Physical.Remote
