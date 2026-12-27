import Poly.TrimTicket
import Poly.PruneLocalSpec
import Poly.PruneBridgeSpec

/-! # A successful new local quote on a declined member must actually delete an edge -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Poly.Weave
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {X : Wiring C.packing G} {w : Solution} {r k : C.Piece}

theorem shrink_eq {H : MGraph} {D : List ℕ} (hh : ∀ e : H.Edge, e.val ∉ D) :
    Outer.Pruned.shrink H D = H := by
  have he : Outer.Pruned.keep H D = Outer.indices H := by
    apply List.filter_eq_self.mpr
    intro i hi
    simp [hh ⟨i,List.mem_range.mp hi⟩]
  have hm : (Outer.indices H).map H.endsN = H.edges := by
    apply List.ext_getElem
    · simp [Outer.indices]
    intro i _ hi
    simp only [List.getElem_map,Outer.indices,List.getElem_range]
    exact List.getD_eq_getElem _ _ hi
  unfold Outer.Pruned.shrink
  rw [he,hm]

theorem prune_hit (h : Recorded d C) (hw : Written d C X w)
    (hx : name d C k ∈ pruneNames canTrim (job d C r) w) :
    HitMember h hw (pruneAll canTrim (job d C r) w) k := by
  let Z := pruneOptions canTrim (job d C r) w (name d C k)
  let s := Z.headD (0,0,0)
  have hZ : s ∈ Z := by
    have hn : !Z.isEmpty := (List.mem_filter.mp hx).2
    unfold s
    cases hz : Z with
    | nil => simp [hz] at hn
    | cons => simp
  have hr := (List.mem_filter.mp hZ).2
  rw [Bool.and_eq_true] at hr
  have hs := hr.2
  have hl := ((pruneNames_iff h hw).mp hx).1
  have hd : name d C k ∈ declined (job d C r) w := (List.mem_filter.mp hl).1
  by_contra hh
  let D := localDrop (job d C r) w (name d C k) s
  have ho (e : X.Wire) : ((encoding h hw).idx e).val ∉ D := by
    intro he
    have ha : C.owner (X.a e) = k := (localDrop_inside h hw he).1
    exact hh ⟨e,List.mem_flatMap.mpr ⟨_,hx,he⟩,ha⟩
  have he : Outer.Pruned.shrink (graph (job d C r).1 w.1) D = graph (job d C r).1 w.1 := by
    apply shrink_eq
    intro i
    obtain ⟨e,rfl⟩ := (encoding h hw).idx.surjective i
    exact ho e
  have hn := (List.mem_filter.mp hd).2
  unfold canTrim at hs
  rw [he] at hs
  simp only [hs,Bool.or_true,Bool.not_true,Bool.false_eq_true] at hn

end Poly.Layout.Physical.Remote
