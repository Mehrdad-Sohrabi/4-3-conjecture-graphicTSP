import Poly.OuterDirectBudget

/-! # Purely combinatorial sufficient conditions for singleton and cycle systems

In these systems it suffices to compute the oriented wiring and its
safe bundle table. The algorithm reads all nontrivial member names and
needs no precomputed local multiplicities or probabilities.
-/
namespace Poly.Outer.Direct
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Assembly Gap.Accounts Poly.Block Poly.Block.Matrix Poly.Repair
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {P : Fin n → Finset X.Wire}
    {d : Trim.Record} {z : Outer.Input}

noncomputable def units (X : Wiring C.packing G) (P : Fin n → Finset X.Wire)
    (k : C.Piece) (R : Finset (Fin n)) : ℕ :=
  (X.outs k).card + if Disjoint (fiber k) R ∧ ¬ Held X P k then 1 else 0

theorem fee_bound (roots : C.Piece → Finset (Fin n))
    (h : (∑ k, units X P k (roots k)) + 2 ≤ 2 * Fintype.card C.Piece + C.defect) :
    ∑ k, fee X P k (roots k) ≤ 4 * ((n : ℝ) - 1) + 2 * C.defect := by
  have he (k : C.Piece) : fee X P k (roots k) =
      4 * ((fiber k).card : ℝ) - 4 + 2 * units X P k (roots k) := by
    unfold fee units
    split <;> push_cast <;> ring
  have ht : (∑ k : C.Piece, (fiber k).card) = n := by
    simp only [fiber,card_filter]
    rw [sum_comm]
    simp
  have h' : (∑ k, (units X P k (roots k) : ℝ)) + 2 ≤
      2 * (Fintype.card C.Piece : ℝ) + C.defect := by exact_mod_cast h
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,← Nat.cast_sum,ht,
    sum_const,nsmul_eq_mul,card_univ]
  rw [← Nat.cast_sum] at h'
  linarith

def Simple (C : Cover G) (z : Outer.Input) : Prop :=
  ∃ (X : Wiring C.packing G) (w : Outer.Encoding X.a X.b z.1)
    (P : Fin n → Finset X.Wire) (v : Fin n),
    (∀ i, w.name i = i.val) ∧ Outer.Requests w z.2 P ∧ Bundle P X.a X.b ∧
    (∀ k, X.Down k) ∧
    (∀ k : C.Piece, (∃ i, fiber k = {i}) ∨
      (∀ i ∈ fiber k, (X.insideAt k i).card = 2) ∧ 4 ≤ (fiber k).card) ∧
    (∀ k : C.Piece, X.outs k = ∅ ↔ v ∈ fiber k) ∧
    (∑ k, units X P k {v}) + 2 ≤ 2 * Fintype.card C.Piece + C.defect

theorem Simple.installed (h : Simple C z) (hd : Trim.Recorded d C) :
    Installed C d (z,circuits d) := by
  obtain ⟨X,w,P,v,hw,hq,hp,ho,hc,he,hu⟩ := h
  refine ⟨X,w,P,v,fun _ => {v},fun k => fee X P k {v},hw,hq,hp,fun _ => Subset.rfl,
    ?_,fee_bound _ hu⟩
  intro k
  refine simple_mode hd (ho k) (hc k) ?_ ?_
  · intro hn
    exact ne_empty_iff_nonempty.mp fun hh =>
      disjoint_left.mp hn ((he k).mp hh) (mem_singleton_self _)
  intro hn
  exact (he k).mpr (by simpa using hn)

def ListsSimple (f : Instance → List Outer.Input) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
    ∀ C : Cover G, ∀ d, Trim.Recorded d C → ∃ z ∈ f (graphInput G,d), Simple C z

theorem ListsSimple.presents {f : Instance → List Outer.Input} (h : ListsSimple f) :
    Presents (expand f) := by
  intro n G hg hn C d hd
  obtain ⟨z,hz,hc⟩ := h hg hn C d hd
  exact ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,hc.installed hd⟩

theorem simple_supplies {f : Instance → List Outer.Input} (h : ListsSimple f) :
    Supplies (choices (plans (expand f))) := script_supplies h.presents

theorem simple_solve {f : Instance → List Outer.Input}
    (hf : ComputableInPolyTime f encInstance (encList Outer.encInput)) (h : ListsSimple f) :
    Solves (tour (Matrix.select (solver (choices (plans (expand f)))))) :=
  script_solve (expand_time hf) h.presents

end Poly.Outer.Direct
