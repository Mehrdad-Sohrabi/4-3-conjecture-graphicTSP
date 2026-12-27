import Poly.SortedValue

/-! # Counting exits without a numbering of abstract wires -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

def howMany (R : Rows) (s : List ℕ) := (s.map fun v => (row R v).length).sum
def covered (T : Rows) (s : List ℕ) := s.any fun v => !(row T v).isEmpty

theorem row_sum (h : Recorded d C) (R : Rows) (k : C.Piece) :
    howMany R (row (fibers d) (name d C k)) = ∑ i ∈ fiber k, (row R i.val).length := by
  obtain ⟨hv,hf⟩ := cell h k
  let s := row (fibers d) (name d C k)
  have he : (fiber k).image Fin.val = s.toFinset := by
    ext x
    rw [← hf]
    simp only [mem_image,mem_elems,List.mem_toFinset]
    exact ⟨fun ⟨i,hi,e⟩ => e ▸ hi,fun hx => ⟨⟨x,hv.2 x hx⟩,hx,rfl⟩⟩
  rw [howMany,← List.sum_toFinset _ hv.1,he.symm,sum_image Fin.val_injective.injOn]

theorem outs_sum (ho : X.Down k) :
    (X.outs k).card = ∑ v ∈ fiber k, (exitsAt X v).card := by
  rw [card_eq_sum_card_fiberwise (t:=fiber k) (f:=X.a)
    (show Set.MapsTo X.a (↑(X.outs k)) (↑(fiber k)) from fun _ he => (mem_filter.mp he).2.1)]
  refine sum_congr rfl fun i hi => congrArg Finset.card ?_
  ext e
  simp only [exitsAt,Wiring.outs,outgoing,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨he,hb⟩,rfl⟩
    exact ⟨rfl,ho e he hb⟩
  rintro ⟨rfl,hl⟩
  exact ⟨⟨hi,fun hb => hl.ne (X.level_eq k hb hi)⟩,rfl⟩

def dropTable (j : Job) (w : Solution) :=
  ramps (graph j.1 w.1) (physicalRanks j.1.2 w)

theorem count_out (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k) :
    howMany (dropTable (job d C r) w) (row (fibers d) (name d C k)) = (X.outs k).card := by
  rw [row_sum h,outs_sum ho]
  refine sum_congr rfl fun i _ => (tape h hw).count (lists_drops h hw i) ?_
  have he : (graph (graphInput G,d) w.1).verts.length = n := by rw [(tape h hw).verts];simp
  change (row (ramps (graph (graphInput G,d) w.1) (physicalRanks d w)) i.val).Nodup
  rw [ramps,he,row_range]
  exact List.Nodup.filter _ List.nodup_range

theorem covered_at (h : Recorded d C) (hw : Written d C X w) :
    covered (gates ((graphInput G,d),w)) (row (fibers d) (name d C k)) ↔ CanHold X k := by
  obtain ⟨P,hp,_,hs⟩ := gates_spec h hw
  obtain ⟨hv,he⟩ := cell h k
  have hm (i : Fin n) :
      (row (gates ((graphInput G,d),w)) i.val).isEmpty = false ↔
        ∃ T, Mandate.Eligible X.a X.b i (exitsAt X i) T := by
    have ht : (tape h hw).Lists (row (gates ((graphInput G,d),w)) i.val) (P i) := hp.mem i
    rw [List.isEmpty_eq_false_iff]
    have eq := (tape h hw).empty_iff ht
    have eq2 : (row (gates ((graphInput G,d),w)) i.val) ≠ [] ↔ (P i).Nonempty :=
      (not_congr eq).trans ne_empty_iff_nonempty
    rw [eq2]
    exact ⟨fun hn => ⟨_,(hs i).sound hn⟩,(hs i).finds⟩
  simp only [covered,List.any_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨j,hj,hg⟩
    let i : Fin n := ⟨j,hv.2 _ hj⟩
    exact ⟨i,he ▸ (mem_elems.mpr hj : i ∈ elems n _),(hm i).mp hg⟩
  rintro ⟨i,hi,hg⟩
  exact ⟨i.val,mem_elems.mp (he.symm ▸ hi),(hm i).mpr hg⟩

end Poly.Layout.Physical
