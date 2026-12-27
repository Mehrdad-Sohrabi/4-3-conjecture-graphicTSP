import Poly.DispatchComplete
import Poly.OuterDirectScripts

/-! # Physical edge list for the outer parity law

The expansion uses a noncomputable ordering of the internal endpoints.
The machine orders endpoints by vertex number. All packing and chosen
intermember edges are read by a single scan of the host. -/
namespace Poly.Layout.Physical
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset Gap.Ear Dispatch

def selectEdge (d : Record) (l : List Pair) (z : Pair) :=
  (row (interior d) z.1).contains z.2 ||
    (leader d z.1 != leader d z.2 && l.contains z)

def graph (p : Input) (l : List Pair) : MGraph where
  verts := List.range (order p.2)
  edges := (edgesOfInput p.1).filter (selectEdge p.2 l)

theorem graph_time : ComputableInPolyTime (fun p : Input × List Pair => graph p.1 p.2)
    (encPair EI EE) encMGraph := by
  apply GraphicTSP.Matching.mk'
  · exact range.comp (order_time.comp (fst EI EE).snd')
  unfold selectEdge EI EE EP Block.Matrix.encInstance
  fun_prop

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {u : Pair}

def serial (X : Wiring C.packing G) (a : X.Wire) := sorted (X.a a).val (X.b a).val

theorem outside (e : ↥X.labels) : serial X (.inr e) = code e.val := by
  change sorted (X.start e).val (X.stop e).val = _
  unfold Wiring.start Wiring.stop code
  split
  · exact sorted_comm _ _
  rfl

theorem inside (e : Contraction.Plan.Interior C.packing) :
    serial X (.inl e) = sorted e.val.1.val e.val.2.val := rfl

theorem equal_sorted {i j k l : Fin n} (he : sorted i.val j.val = sorted k.val l.val) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  unfold sorted at he
  split_ifs at he <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj he <;>
    first | exact .inl ⟨Fin.ext h₁,Fin.ext h₂⟩
          | exact .inr ⟨Fin.ext h₁,Fin.ext h₂⟩
          | exact .inl ⟨Fin.ext h₂,Fin.ext h₁⟩
          | exact .inr ⟨Fin.ext h₂,Fin.ext h₁⟩

theorem separate (i : Contraction.Plan.Interior C.packing) (e : ↥X.labels) :
    serial X (.inl i) ≠ serial X (.inr e) := by
  rw [inside,outside]
  intro he
  have h := (internal.mp i.property.1).2
  rcases equal_sorted (k:=e.val.val.1) (l:=e.val.val.2) he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rw [h₁,h₂] at h
  · exact e.val.property.2.1 h
  exact e.val.property.2.1 h.symm

theorem serial_inj (X : Wiring C.packing G) : Function.Injective (serial X) := by
  rintro (i|i) (j|j) he
  · rw [inside,inside] at he
    rcases equal_sorted he with ⟨a,b⟩|⟨a,b⟩
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext a b))
    have h := i.property.2
    rw [a,b] at h
    exact (lt_asymm j.property.2 h).elim
  · exact (separate i j he).elim
  · exact (separate j i he.symm).elim
  rw [outside,outside] at he
  exact congrArg Sum.inr (Subtype.ext (code_inj he))

theorem mem_edges (h : Recorded d C) (hw : Written d C X w) :
    u ∈ (graph (graphInput G,d) w.1).edges ↔ ∃ e, serial X e = u := by
  simp only [graph,List.mem_filter,selectEdge,Bool.or_eq_true,List.contains_iff_mem,
    Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨he,hm⟩
    obtain ⟨i,j,hl,ha,rfl⟩ := (mem_edgesOfInput_graphInput _).mp he
    rcases hm with hi|⟨hne,hc⟩
    · obtain ⟨e,hj⟩ := Contraction.Plan.inner_edge ((interior_codes h).2 i j |>.mp hi)
      refine ⟨.inl e,?_⟩
      rw [inside]
      rcases hj with he|he
      · rw [he];exact ite_eq_left (Fin.lt_def.mp hl)
      rw [he,sorted_comm];exact ite_eq_left (Fin.lt_def.mp hl)
    obtain ⟨e,hj⟩ := labelled ha (mt (leader_iff h i j).mpr hne)
    have hh := (code_eq e hj).trans (ite_eq_left (Fin.lt_def.mp hl))
    exact ⟨.inr ⟨e,(hw.1 e).mpr (hh.symm ▸ hc)⟩,outside _ |>.trans hh⟩
  rintro ⟨(e|e),rfl⟩
  · have hc := e.property.1
    have ha := X.host hc.1
    rw [inside,sorted]
    split
    next hl => exact ⟨(edge_iff _ _).mpr ⟨hl,ha⟩,.inl (((interior_codes h).2 _ _).mpr hc)⟩
    next hl =>
      exact ⟨(edge_iff _ _).mpr ⟨(lt_or_gt_of_ne ha.ne).resolve_left hl,ha.symm⟩,
        .inl (((interior_codes h).2 _ _).mpr hc.symm)⟩
  rw [outside]
  obtain ⟨ha,hb⟩ := List.mem_filter.mp (code_mem h e.val)
  exact ⟨ha,.inr ⟨bne_iff_ne.mp hb,(hw.1 _).mp e.property⟩⟩

end Poly.Layout.Physical
