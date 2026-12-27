import Poly.DualRunCheck
import Poly.PruneLocalStrong
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}
open Poly.Coupling.Source (addEdge)
open Gap.Source

theorem extended_wf {H : MGraph} (h : H.WF) {p q : ℕ}
    (hp : p ∈ H.verts) (hq : q ∈ H.verts) (hn : p ≠ q) : (addEdge H p q).WF := by
  refine ⟨h.1,?_⟩
  rintro e he
  rcases List.mem_cons.mp he with rfl|he
  · exact ⟨hp,hq,hn⟩
  exact h.2 _ he

theorem cut_iff (h : Recorded d C) (k : C.Piece) (s : Trio) (p a : ↥(fiber k)) (hne : p ≠ a) :
    let J := cut3 (room (graphInput G,d) (name d C k)) s
    pruneStrong (addEdge (addEdge J p.val.val a.val.val) p.val.val a.val.val) ↔
      ∀ S : Finset ↥(fiber k), S.Nonempty → p ∉ S → a ∉ S → 2 ≤ Shore.d (subGraph d C k s) S := by
  let J := cut3 (room (graphInput G,d) (name d C k)) s
  let z := sub_inside h k s
  have hv (x : ↥(fiber k)) : x.val.val ∈ J.verts :=
    mem_elems.mp (show x.val ∈ elems n J.verts by rw [z.sites];exact x.property)
  have hn : p.val.val ≠ a.val.val := fun he => hne (Subtype.ext (Fin.ext he))
  have hf := extended_wf z.wf (hv p) (hv a) hn
  dsimp only
  rw [pruneStrong_iff (extended_wf hf (hv p) (hv a) hn)]
  constructor
  · intro hc A hA hp ha
    let q : ↥(fiber k) ↪ ℕ := ⟨fun i => i.val.val,fun _ _ e => Subtype.ext (Fin.ext e)⟩
    let U := A.map q
    have hm (x : ↥(fiber k)) : x ∈ A ↔ x.val.val ∈ U :=
      (show q x ∈ A.map q ↔ x ∈ A from mem_map' _).symm
    have hx : Cut.Proper J U := by
      refine ⟨?_,hA.map,_,hv p,mt (hm p).mpr hp⟩
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact List.mem_toFinset.mpr (hv j)
    have hb := hc U hx
    rw [Unlock.extra,Unlock.extra,sub_delta h k s hm] at hb
    simpa [Cut.fee,←hm,hp,ha] using hb
  rintro hc U ⟨hu,⟨x,hx⟩,y,hy,hy'⟩
  let A : Finset ↥(fiber k) := univ.filter (fun i => i.val.val ∈ U)
  have hm (x : ↥(fiber k)) : x ∈ A ↔ x.val.val ∈ U := by simp [A]
  have read (i : ℕ) (hi : i ∈ J.verts) : ∃ j : ↥(fiber k), j.val.val = i :=
    ⟨⟨⟨i,z.bound _ hi⟩,z.contains _ hi⟩,rfl⟩
  obtain ⟨u,rfl⟩ := read x (List.mem_toFinset.mp (hu hx))
  obtain ⟨v,rfl⟩ := read y hy
  rw [Unlock.extra,Unlock.extra,sub_delta h k s hm]
  simp only [Cut.fee,←hm]
  split
  · rename_i he
    simp only [zero_add]
    by_cases hp : p ∈ A
    · rw [← Shore.flip]
      exact hc _ ⟨v,mem_compl.mpr (mt (hm v).mp hy')⟩ (by simp [hp]) (by simp [he.mp hp])
    exact hc A ⟨u,(hm u).mpr hx⟩ hp (mt he.mpr hp)
  omega

end Poly.Layout.Physical.Remote
