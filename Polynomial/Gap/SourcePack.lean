import Gap.SourceChains

/-! Index a finite graph with labelled edges as a GraphicTSP multigraph.
The precise bijections are retained for use with the turn construction. -/
noncomputable section
namespace Gap.Source
open Finset Labelled GraphicTSP
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

structure Pack (V E : Type) where
  a : E → V
  b : E → V

namespace Pack
variable (P : Pack V E)

def key (v : V) := (Fintype.equivFin V v).val

omit [DecidableEq V] in
theorem inj : Function.Injective (key (V:=V)) :=
  fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)

def graph : MGraph where
  verts := List.range (Fintype.card V)
  edges := List.ofFn (fun i : Fin (Fintype.card E) =>
    let e := (Fintype.equivFin E).symm i
    (key (P.a e),key (P.b e)))

def num : E ≃ P.graph.Edge :=
  (Fintype.equivFin E).trans (finCongr (by simp [graph]))

omit [DecidableEq V] in
theorem ends (e : E) :
    P.graph.ends (P.num e) = (key (P.a e),key (P.b e)) := by
  simp only [MGraph.ends,graph,List.get_ofFn]
  change (key (P.a ((Fintype.equivFin E).symm (Fintype.equivFin E e))),
    key (P.b ((Fintype.equivFin E).symm (Fintype.equivFin E e)))) = _
  rw [Equiv.symm_apply_apply]

omit [DecidableEq V] in
theorem mem (v : V) : key v ∈ P.graph.verts :=
  List.mem_range.mpr (Fintype.equivFin V v).isLt

omit [DecidableEq V] in
theorem onto (i : ℕ) (hi : i ∈ P.graph.verts) : ∃ v : V, key v = i := by
  let t : Fin (Fintype.card V) := ⟨i,List.mem_range.mp hi⟩
  exact ⟨(Fintype.equivFin V).symm t,by simp [key,t]⟩

omit [DecidableEq V] in
theorem wf (hl : ∀ e, P.a e ≠ P.b e) : P.graph.WF := by
  refine ⟨List.nodup_range,?_⟩
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨P.mem _,P.mem _,fun he => hl _ (inj he)⟩

omit [DecidableEq V] in
theorem incident (v : V) (e : E) :
    P.graph.Incident (P.num e) (key v) ↔ P.a e = v ∨ P.b e = v := by
  simp [MGraph.Incident,P.ends,inj.eq_iff]

theorem degree (v : V) :
    P.graph.deg (key v) = (inc P.a P.b v).card := by
  simp only [MGraph.deg,inc,card_filter,← P.num.sum_comp,P.incident]

end Pack
end Gap.Source
