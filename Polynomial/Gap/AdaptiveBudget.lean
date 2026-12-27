import Gap.AdaptiveBarrier

/-! # A two-unit budget for a Tutte obstruction

Each blocked vertex supplies three units. The common label uses two.
Each forbidden label contributes two more. A nontrivial odd component
uses at least two units beyond its basic cost of three.
-/
noncomputable section
namespace Gap.Adaptive.Obstruction
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
variable {J : MGraph} {b d e : J.Edge} {z c : ℕ}
    {I : Type} [Fintype I] {B : Finset ℕ} {O : I → Finset ℕ}

def boundary (J : MGraph) (S : Finset ℕ) := univ.filter (Crosses J S.toList)
def hits (O : I → Finset ℕ) (f : J.Edge) :=
  (univ.filter fun i => Crosses J (O i).toList f).card
def occ (O : I → Finset ℕ) (v : ℕ) := (univ.filter fun i => v ∈ O i).card
def cost (B : Finset ℕ) (d e f : J.Edge) : ℕ :=
  (if (J.ends f).1 ∈ B then 1 else 0) + (if (J.ends f).2 ∈ B then 1 else 0) +
    (if f = d then 2 else 0) + (if f = e then 2 else 0)
def slack (B : Finset ℕ) (O : I → Finset ℕ) (b d e f : J.Edge) :=
  cost B d e f - (hits O f + if f = b then 2 else 0)
def extra (J : MGraph) (O : I → Finset ℕ) (i : I) := (boundary J (O i)).card - 3

lemma hits_le (O : I → Finset ℕ) (f : J.Edge) :
    hits O f ≤ occ O (J.ends f).1 + occ O (J.ends f).2 := by
  unfold occ hits
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  simp only [mem_filter,mem_univ,true_and,mem_union,Crosses,mem_toList] at hi ⊢
  tauto

lemma no_occ (u : ℕ) (hn : ∀ i, u ∉ O i) : occ O u = 0 := by
  simp [occ,hn]

namespace Barrier
variable (A : Barrier J z c d e B O)
include A

lemma one_occ (v : ℕ) : occ O v ≤ 1 := by
  exact card_le_one.mpr fun i hi j hj => A.unique i j v (mem_filter.mp hi).2 (mem_filter.mp hj).2

lemma zero_occ {v : ℕ} (hv : v ∈ B) : occ O v = 0 :=
  no_occ v fun i hi => A.outside i _ hi hv

lemma used_le (hb : Joins b z c) (f : J.Edge) :
    hits O f + (if f = b then 2 else 0) ≤ cost B d e f := by
  have h := hits_le O f
  have h₁ := A.one_occ (J.ends f).1
  have h₂ := A.one_occ (J.ends f).2
  unfold cost
  by_cases heq : f = b
  · subst f
    have hs : (J.ends b).1 ∈ B ∧ (J.ends b).2 ∈ B := by
      rcases hb with hb|hb <;> rw [hb] <;> exact by grind [Barrier]
    rw [A.zero_occ hs.1,A.zero_occ hs.2] at h
    rw [ite_eq_left rfl,ite_eq_left hs.1,ite_eq_left hs.2]
    omega
  rw [ite_eq_right heq]
  by_cases hu : (J.ends f).1 ∈ B
  · rw [A.zero_occ hu] at h
    rw [ite_eq_left hu]; omega
  by_cases hv : (J.ends f).2 ∈ B
  · rw [A.zero_occ hv] at h
    rw [ite_eq_left hv]; omega
  by_cases hd : f = d
  · rw [ite_eq_left hd]; omega
  by_cases he : f = e
  · rw [ite_eq_left he]; omega
  have hh : hits O f = 0 := by
    simp only [hits,card_eq_zero,filter_eq_empty_iff,mem_univ,true_implies,Crosses,mem_toList]
    intro i
    have := A.together f hd he hu hv i
    tauto
  omega

lemma sum_cost (h : Primitive J) :
    ∑ f, cost B d e f = 3 * B.card + 4 := by
  have hh : (∑ v ∈ B, (univ.filter (fun f => J.Incident f v)).card) = 3 * B.card := by
    change (∑ v ∈ B, J.deg v) = _
    rw [sum_congr rfl (fun v hv => h.cubic v (A.blocked _ hv)),sum_const,smul_eq_mul,mul_comm]
  simp only [card_filter] at hh
  rw [sum_comm] at hh
  have eq (f : J.Edge) : ∑ v ∈ B, (if J.Incident f v then 1 else 0 : ℕ) =
      (if (J.ends f).1 ∈ B then 1 else 0) + (if (J.ends f).2 ∈ B then 1 else 0) := by
    have split (v : ℕ) : (if J.Incident f v then 1 else 0 : ℕ) =
        (if (J.ends f).1 = v then 1 else 0) + (if (J.ends f).2 = v then 1 else 0) := by
      have hn := h.wf.fst_ne_snd f
      unfold MGraph.Incident
      split_ifs <;> grind
    simp only [split,sum_add_distrib,sum_ite_eq]
  simp only [eq,sum_add_distrib] at hh
  simp only [cost,sum_add_distrib,hh,sum_ite_eq',mem_univ,ite_true]

lemma cuts (h : Primitive J) (i : I) :
    5 ≤ (boundary J (O i)).card ∨ ∃ v ∈ J.verts, ∀ f, Crosses J (O i).toList f ↔ J.Incident f v :=
  h.oddCut _ ⟨nodup_toList _,fun _ hv => A.verts i _ (mem_toList.mp hv),by simpa using A.odd i⟩

lemma budget (h : Primitive J) (hb : Joins b z c) :
    (∑ i, extra J O i) + (∑ f, slack B O b d e f) ≤ 2 := by
  have hw (f : J.Edge) : hits O f + (if f = b then 2 else 0) + slack B O b d e f =
      cost B d e f := Nat.add_sub_of_le (A.used_le hb f)
  have hw' := sum_congr (s₁ := univ) rfl (fun f _ => hw f)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,A.sum_cost h] at hw'
  have hx (i : I) : 3 + extra J O i = (boundary J (O i)).card := by
    apply Nat.add_sub_of_le
    rcases A.cuts h i with hh|⟨v,hv,he⟩
    · omega
    have eq : boundary J (O i) = univ.filter (fun f => J.Incident f v) :=
      filter_congr fun f _ => he f
    exact le_of_eq ((h.cubic v hv).symm.trans (congrArg card eq.symm))
  have hx' := sum_congr (s₁ := univ) rfl (fun i _ => hx i)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ] at hx'
  have hy : (∑ f : J.Edge, hits O f) = ∑ i, (boundary J (O i)).card := by
    simp only [hits,boundary,card_filter]
    rw [sum_comm]
  have := A.enough
  omega

end Barrier
end Gap.Adaptive.Obstruction
