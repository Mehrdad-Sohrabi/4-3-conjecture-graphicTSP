import Poly.MatchIndexed
import Poly.Primitive
import Gap.AdaptiveMatching
import GraphicTSP.Found.Spec

/-! # Specialization to the labelled cubic leaves of the rounding proof -/
namespace Poly.Matching.Graph
open GraphicTSP GraphicTSP.Matching Finset
variable {G : MGraph} (hG : G.WF)
open Poly.Primitive

include hG

theorem odd_row {C} (h : (H hG).odd C) :
    ∃ S, IsOddSet G S ∧ C = rowOf G S := by
  obtain ⟨A,ha,rfl⟩ := h
  let B := A.image Subtype.val
  refine ⟨B.toList,⟨B.nodup_toList,?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_toList.mp hv)
    exact List.mem_toFinset.mp u.property
  · simpa [B,card_image_of_injective _ Subtype.val_injective] using ha
  rw [inverse_row hG]
  have heq : inverse G B.toList = A := by
    ext u
    simp [B,inverse]
  rw [heq]

theorem degree_three (hc : G.IsCubic) {C} (h : (H hG).star C) : C.card = 3 := by
  obtain ⟨v,rfl⟩ := h
  have he := hc v.val (List.mem_toFinset.mp v.property)
  simpa [left,right,Subtype.ext_iff,MGraph.deg,MGraph.Incident] using he

theorem cubic_system (hc : G.IsCubic) (hb : G.NoBridge) : Cubic (H hG) := by
  refine ⟨fun _ => degree_three hG hc,?_⟩
  intro C h
  obtain ⟨S,hs,rfl⟩ := odd_row hG h
  have ho := odd_card_crosses_of_isCubic hG hc hs
  rw [Nat.odd_iff] at ho
  unfold rowOf
  by_contra! hn
  have hsmall (n : ℕ) (h₁ : n % 2 = 1) (h₂ : n < 3) : n = 1 := by omega
  have h₁ := hsmall _ ho hn
  obtain ⟨e,he⟩ := card_eq_one.mp h₁
  have hiff (f : G.Edge) : Crosses G S f ↔ f = e := by
    have hh : f ∈ univ.filter (Crosses G S) ↔ f = e := by rw [he,mem_singleton]
    simpa using hh
  have hsame (f : G.Edge) (hne : f ≠ e) : (G.ends f).1 ∈ S ↔ (G.ends f).2 ∈ S := by
    have hh : ¬Crosses G S f := mt (hiff f).mp hne
    unfold Crosses at hh
    tauto
  have := MGraph.Linked.iff_of_forall (P:=(· ∈ S)) hsame (hb e)
  have h' := (hiff e).mpr rfl
  unfold Crosses at h'
  tauto

omit hG in
theorem primitive_system (hp : Gap.Adaptive.Primitive G) :
    Cubic (H hp.wf) ∧ NoSmallShore (H hp.wf) := by
  have hs : NoSmallShore (H hp.wf) := by
    intro C h hlt
    obtain ⟨S,hS,rfl⟩ := odd_row hp.wf h
    rcases hp.oddCut S hS with h|⟨v,hv,h⟩
    · exact (not_lt_of_ge h hlt).elim
    rw [show rowOf G S = rowOf G [v] from filter_congr fun e _ =>
      (h e).trans (crosses_singleton hp.wf.fst_ne_snd v e).symm]
    exact singleton_star hp.wf hv
  refine ⟨⟨fun _ => degree_three hp.wf hp.cubic,?_⟩,hs⟩
  intro C h
  by_cases hlt : C.card < 5
  · exact (degree_three hp.wf hp.cubic (hs C h hlt)).ge
  omega

variable (hd : 1 ≤ G.edges.length) {s : Linear.IntegerSolver}

def leafOracle (s : Linear.IntegerSolver) (hG : G.WF) (hd : 1 ≤ G.edges.length) :=
  oracle hG hd (Linear.program s (rowIndex hG) (colIndex hG))

theorem leaf_ok (hs : Linear.Solves s) (hc : Cubic (H hG)) :
    Correct (H hG) (leafOracle s hG hd) :=
  oracle_ok hG hd _ (Linear.program_exact hs _ _) (cubic_point hc) (by norm_num [thirds])

theorem leaf_ordinary (hs : Linear.Solves s) (hc : G.IsCubic) (hb : G.NoBridge) :
    ListSpec (H hG) (ordinary (leafOracle s hG hd)) :=
  ordinary_ok (leaf_ok hG hd hs (cubic_system hG hc hb)) (by simpa using hd)
    (cubic_system hG hc hb)

omit hG in
theorem leaf_distinguished (hs : Linear.Solves s) (hp : Gap.Adaptive.Primitive G)
    {M : Finset G.Edge} (hm : IsPerfectMatching G (· ∈ M)) :
    let p := distinguished (leafOracle s hp.wf hd) M
    ListSpec (H hp.wf) p ∧ ⟨M,p.den/6⟩ ∈ p.cells ∧ 6*(p.den/6) = p.den := by
  obtain ⟨hc,hno⟩ := primitive_system hp
  exact distinguished_ok (leaf_ok hp.wf hd hs hc) (by simpa using hd)
    hc hno ((perfect_iff hp.wf _).mpr hm)

end Poly.Matching.Graph
