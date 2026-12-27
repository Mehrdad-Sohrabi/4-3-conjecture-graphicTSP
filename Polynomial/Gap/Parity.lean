import Gap.Distribution
import GraphicTSP.Found.Join.TwoThirds

/-! # Lemma 5.1 on finite loopless multigraphs
We convert the signed rational price guarantee of BSS Theorem 2.13
into one distribution satisfying all edge and vertex conditions.
-/
open Finset GraphicTSP
noncomputable section
namespace Gap

theorem parity_BSS (G : MGraph) (hw : G.WF) (hb : G.NoBridge) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → G.Edge → Bool),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i v, v ∈ G.verts → Even (G.degOf (G.ind (B i)) v) ∧
      (G.deg v = 3 → G.degOf (G.ind (B i)) v = 2)) ∧
    ∀ e, (∑ i, if B i e then p i else 0) = 2 / 3 := by
  let D := G.verts.filter (fun v => decide (G.deg v = 3))
  have hd : ∀ v ∈ D, G.deg v = 3 := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
  have hr (w : G.Edge → ℚ) := (twoThirdsSpec G w D hw hb hd).1
  obtain ⟨I, inst, p, B, hp, hsum, hB, hm⟩ := joint_marginals (G.EvenOn D)
    (fun w => by simpa only [MGraph.wsum, ite_true] using hr w)
  exact ⟨I, inst, p, B, hp, hsum, fun i v hv => ⟨(hB i).1 v hv, fun h =>
    (hB i).2 v (by simp [D,hv,h])⟩, hm⟩

namespace Labelled
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (a b : E → V)

def noBridge : Prop :=
  ∀ (S : Finset V) (e : E), a e ∈ S → b e ∉ S →
    ∃ d, d ≠ e ∧ (a d ∈ S ↔ b d ∉ S)

def inc (v : V) : Finset E := univ.filter fun e => a e = v ∨ b e = v

private def idV (v : V) : ℕ := (Fintype.equivFin V v).val
omit [DecidableEq V] in
private theorem injV : Function.Injective (idV (V:=V)) :=
  fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)

private def graph : MGraph where
  verts := List.range (Fintype.card V)
  edges := List.ofFn (fun i : Fin (Fintype.card E) =>
    let e := (Fintype.equivFin E).symm i
    (idV (a e), idV (b e)))

private def posE : E ≃ (graph a b).Edge :=
  (Fintype.equivFin E).trans (finCongr (by simp [graph]))

omit [DecidableEq V] in
private theorem ends (e : E) :
    (graph a b).ends (posE a b e) = (idV (a e), idV (b e)) := by
  simp only [MGraph.ends, graph, List.get_ofFn]
  change (idV (a ((Fintype.equivFin E).symm (Fintype.equivFin E e))),
    idV (b ((Fintype.equivFin E).symm (Fintype.equivFin E e)))) = _
  rw [Equiv.symm_apply_apply]

omit [DecidableEq V] in
private theorem mem (v : V) : idV v ∈ (graph a b).verts :=
  List.mem_range.mpr (Fintype.equivFin V v).isLt

omit [DecidableEq V] in
private theorem wf (hl : ∀ e, a e ≠ b e) : (graph a b).WF := by
  refine ⟨List.nodup_range, ?_⟩
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨mem a b _, mem a b _, fun he => hl _ (injV he)⟩

private theorem nb (hb : noBridge a b) : (graph a b).NoBridge := by
  classical
  intro f
  obtain ⟨e,rfl⟩ := (posE a b).surjective f
  rw [ends]
  let R := (graph a b).Linked (fun d => d ≠ posE a b e)
  let S := univ.filter fun v : V => R (idV (a e)) (idV v)
  have he : a e ∈ S := mem_filter.mpr ⟨mem_univ _, MGraph.Linked.refl (G:=graph a b) (fun d => d ≠ posE a b e) (idV (a e))⟩
  change R (idV (a e)) (idV (b e))
  by_contra h
  have he' : b e ∉ S := fun h' => h (mem_filter.mp h').2
  obtain ⟨d, hd, hcross⟩ := hb S e he he'
  have hl : R (idV (a d)) (idV (b d)) := by
    have hlink := MGraph.linked_ends (G:=graph a b)
      (S:=fun j => j ≠ posE a b e) (e:=posE a b d) ((posE a b).injective.ne hd)
    rw [ends] at hlink
    exact hlink
  have heq : a d ∈ S ↔ b d ∈ S :=
    ⟨fun ha => mem_filter.mpr ⟨mem_univ _, MGraph.Linked.trans (mem_filter.mp ha).2 hl⟩,
     fun ha => mem_filter.mpr ⟨mem_univ _, MGraph.Linked.trans (mem_filter.mp ha).2
       (MGraph.Linked.symm hl)⟩⟩
  tauto

private theorem degOf (v : V) (m : (graph a b).Edge → ℕ) :
    (graph a b).degOf m (idV v) = ∑ e ∈ inc a b v, m (posE a b e) := by
  rw [MGraph.degOf, ← (posE a b).sum_comp, inc, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  simp [MGraph.Incident, ends, injV.eq_iff]

theorem parity (hl : ∀ e, a e ≠ b e) (hb : noBridge a b) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → E → Bool),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i v, Even ((inc a b v).filter fun e => B i e).card ∧
      ((inc a b v).card = 3 → ((inc a b v).filter fun e => B i e).card = 2)) ∧
    ∀ e, (∑ i, if B i e then p i else 0) = 2 / 3 := by
  obtain ⟨I,inst,p,B,hp,hs,hB,hm⟩ := parity_BSS _ (wf a b hl) (nb a b hb)
  refine ⟨I,inst,p,fun i e => B i (posE a b e),hp,hs,?_,fun e => hm _⟩
  intro i v
  have h := hB i _ (mem a b v)
  rw [MGraph.deg_eq_degOf_one, degOf, degOf] at h
  simpa only [MGraph.ind, Pi.one_apply, sum_const, smul_eq_mul, mul_one, card_filter] using h
end Labelled
end Gap
