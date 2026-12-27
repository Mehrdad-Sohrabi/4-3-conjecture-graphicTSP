import Poly.CutData

/-! # Both descents and the source positions of the splice -/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
variable {G : MGraph} {S : Ids} {b : Bool} {i : ℕ}

def Split (G : MGraph) (S : Ids) := good G S 2 ∨ good G S 3

theorem picked (h : options G ≠ []) : Split G (pick G) := by
  have hh : pick G ∈ options G := by
    unfold pick
    cases he : options G with
    | nil => contradiction
    | cons a l => simp
  rcases List.mem_append.mp hh with ha|ha
  · exact Or.inl (List.mem_filter.mp ha).2
  exact Or.inr (List.mem_filter.mp ha).2

theorem partition (G : MGraph) (S : Ids) :
    (side G S true).length + (side G S false).length = G.verts.length := by
  unfold side
  generalize G.verts = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : S.contains i <;> simp only [List.filter_cons,h] <;> simp at ih ⊢ <;> omega

theorem complementary (G : MGraph) (S : Ids) :
    (cuts G S).length + (localIds G S b).length ≤ G.edges.length := by
  apply le_trans _ (show (ids G).length ≤ G.edges.length from List.length_range.le)
  unfold cuts localIds cross
  generalize ids G = l
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    cases h : S.contains (G.endsN i).1 <;> cases h' : S.contains (G.endsN i).2 <;>
      cases b <;> simp only [List.filter_cons,h,h'] <;> simp at ih ⊢ <;> omega

theorem child_edges (G : MGraph) (S : Ids) (b : Bool) :
    (child G S b).edges.length = front G S + (localIds G S b).length := by
  unfold child front virtuals
  dsimp only
  split <;> simp [add_comm]

theorem child_bound (G : MGraph) (S : Ids) (b : Bool) :
    (child G S b).edges.length ≤ G.edges.length := by
  rw [child_edges]
  have h := complementary (b:=b) G S
  unfold front pair
  split
  · rename_i hs
    simp only [beq_iff_eq] at hs
    omega
  exact h

theorem Split.shape (h : Split G S) :
    ((front G S = 1 ∧ 2 ≤ (child G S true).card ∧ 2 ≤ (child G S false).card ∧
      (child G S true).card + (child G S false).card = G.card) ∨
     (front G S = 3 ∧ 4 ≤ (child G S true).card ∧ 4 ≤ (child G S false).card ∧
      (child G S true).card + (child G S false).card = G.card+2)) := by
  have hp := partition G S
  simp only [Split,good,decide_eq_true_eq] at h
  rcases h with ⟨he,ht,hf⟩|⟨he,ht,hf⟩
  · left; simp [front,pair,he,child,MGraph.card,ht,hf,hp]
  right
  simp [front,pair,he,child,MGraph.card]
  omega

theorem Split.shrink (h : Split G S) (b : Bool) : (child G S b).card < G.card := by
  have := h.shape
  cases b <;> omega

theorem Split.cost (h : Split G S) :
    Tree.potential (child G S true).card + Tree.potential (child G S false).card + 1 ≤
    Tree.potential G.card := by
  have := h.shape
  unfold Tree.potential
  split_ifs <;> omega

theorem source_bound (h : Split G S) (hi : i ∈ ids G) :
    source G S i < (child G S true).edges.length + (child G S false).edges.length := by
  rw [source,child_edges,child_edges]
  have hf : 0 < front G S := by have := h.shape; omega
  split
  next hc =>
    have hh := List.idxOf_lt_length_of_mem
      (show i ∈ cuts G S from List.mem_filter.mpr ⟨hi,hc⟩)
    unfold front
    split <;> omega
  next hc =>
    have he : S.contains (G.endsN i).1 = S.contains (G.endsN i).2 := by
      simpa [cross] using hc
    split
    next hh =>
      have hmem : i ∈ localIds G S true := List.mem_filter.mpr ⟨hi,by simp only [← he, Bool.and_eq_true,beq_iff_eq];simp_all⟩
      have := List.idxOf_lt_length_of_mem hmem
      omega
    next hh =>
      have hmem : i ∈ localIds G S false := List.mem_filter.mpr ⟨hi,by simp only [← he, Bool.and_eq_true,beq_iff_eq];simp_all⟩
      have := List.idxOf_lt_length_of_mem hmem
      omega

theorem wire_ok (h : Split G S) :
    (wire G S).1.1.length = G.edges.length ∧
    (∀ i ∈ (wire G S).1.1, i < (child G S true).edges.length + (child G S false).edges.length) ∧
    (wire G S).1.2 = (wire G S).2 ∧
    ((wire G S).2 = [0] ∨ (wire G S).2 = [0,1,2]) := by
  refine ⟨by simp [wire,ids],?_,rfl,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact source_bound h hj
  change List.range (front G S) = [0] ∨ List.range (front G S) = [0,1,2]
  rcases h.shape with ⟨he,_⟩|⟨he,_⟩ <;> rw [he] <;> decide

end Poly.Cut
