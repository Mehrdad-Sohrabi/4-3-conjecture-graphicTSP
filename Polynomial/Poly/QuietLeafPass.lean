import Poly.QuietLeafPassRoute

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
open Poly.Weave Mandate.Staged
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {P : Fin n → Finset X.Wire} {A B : X.Wire → Fin n} {s : Sheet} {z : Quadruple}
    {Z : Finset (Fin n)} {x y : ↥Z} {i j : X.Wire}

set_option maxHeartbeats 600000 in
theorem leafConditions_iff (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hr : Outer.Requests (encoding h hw) (leafTickets (job d C r) w (name d C k) z) P)
    (hb : LeafWork X r k (fun i => leafRank (job d C r) w (name d C k) z i.val) P A B)
    (hs : LeafSheetSpec h hw k Z x y i j s) :
    let H := graph (graphInput G,d) w.1
    leafConditions (leafInput (job d C r) w (name d C k)) z
      (leafTickets (job d C r) w (name d C k) z) s
      (leafEnd H s.1.1 s.1.2.1) (leafEnd H s.1.1 s.1.2.2) = true ↔
    LeafPass Z x.val y.val i j P A B := by
  intro H
  let D := tape h hw
  let p := leafInput (job d C r) w (name d C k)
  let T := leafTickets (job d C r) w (name d C k) z
  have he (v : Fin n) (hv : v ∈ Z) : D.Lists (Mandate.Staged.exitsAt p z v.val) (exits A v) :=
    Mandate.Staged.exits_read D (z:=z) (q:=false) (fits h hw ho k) hb.flip hb.rank (hs.sub hv)
  have ht : D.Lists (row T y.val.val) (P y.val) := hr.mem _
  have hx : s.1.2.1 = D.pos i := hs.first
  have hy : s.1.2.2 = D.pos j := hs.second
  have ha : (D.pos i ∉ Mandate.Staged.exitsAt p z x.val.val) ↔ B i = x.val := by
    rw [D.member (he _ x.property)]
    simp only [Labelled.exits,mem_filter,mem_univ,true_and]
    have h₁ := hs.left
    have h₂ := hb.flip i
    have h₃ := x.property
    unfold OuterSite at h₁
    grind
  have hd : D.pos j ∈ Mandate.Staged.exitsAt p z y.val.val ↔ A j = y.val := by
    rw [D.member (he _ y.property)]
    simp only [Labelled.exits,mem_filter,mem_univ,true_and]
  have hp : (Mandate.Staged.exitsAt p z y.val.val).all (row T y.val.val).contains = true ↔
      P y.val = exits A y.val ∧ (P y.val).card = 2 := by
    simp only [List.all_eq_true,List.contains_iff_mem]
    constructor
    · intro hq
      have hh : exits A y.val ⊆ P y.val := fun e he' =>
        (D.member ht).mp (hq _ ((D.member (he _ y.property)).mpr he'))
      obtain ⟨h₁,h₂,_⟩ := (hb.best _ (hs.sub y.property)).sound
        ((ne_empty_iff_nonempty.mp (hb.nonempty _ (hs.sub y.property))).mono hh)
      exact ⟨Subset.antisymm h₂ hh,h₁⟩
    rintro ⟨hh,_⟩ m hm
    obtain ⟨e,he',rfl⟩ := (he _ y.property _).mp hm
    exact (D.member ht).mpr (hh.symm ▸ he')
  change leafConditions p z T s _ _ = true ↔ _
  rw [hx,hy,leafEnd_read D hs.verts hs.left,leafEnd_read D hs.verts hs.right]
  simp only [leafConditions,hx,hy,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,ha,hd,hp,leafRoute_iff D (p:=p) rfl hs.sub hs.verts hb.flip he]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d,e⟩ => ⟨a,b,c,d,e⟩,fun l =>
    ⟨⟨⟨l.enter,l.leave⟩,l.route⟩,l.pair,l.size⟩⟩

theorem checkedLeafPass_iff (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hr : Outer.Requests (encoding h hw) (leafTickets (job d C r) w (name d C k) z) P)
    (hb : LeafWork X r k (fun i => leafRank (job d C r) w (name d C k) z i.val) P A B) :
    checkedLeafPass (job d C r) w (name d C k) z s = true ↔
    ∃ (Z : Finset (Fin n)) (x y : ↥Z) (i j : X.Wire), LeafSheetSpec h hw k Z x y i j s ∧
      LeafPass Z x.val y.val i j P A B := by
  unfold checkedLeafPass
  simp only [Bool.and_eq_true,checkedLeaf_iff h hw]
  constructor
  · rintro ⟨⟨Z,x,y,i,j,hs,_⟩,hl⟩
    exact ⟨Z,x,y,i,j,hs,(leafConditions_iff h hw ho hr hb hs).mp hl⟩
  rintro ⟨Z,x,y,i,j,hs,hl⟩
  exact ⟨⟨Z,x,y,i,j,hs,by simp⟩,(leafConditions_iff h hw ho hr hb hs).mpr hl⟩

end Poly.Layout.Physical.Remote
