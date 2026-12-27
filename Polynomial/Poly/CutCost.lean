import Poly.CutTape

/-! # Uniform bit bounds, including malformed input graphs -/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
variable {G : MGraph} {S : Ids} {B i : ℕ}

structure Small (B : ℕ) (G : MGraph) : Prop where
  n : G.card ≤ B
  d : G.edges.length ≤ B
  verts : ∀ v ∈ G.verts, v ≤ B
  ends : ∀ p ∈ G.edges, p.1 ≤ B ∧ p.2 ≤ B

theorem initial (G : MGraph) : Small (encMGraph G).length G :=
  ⟨length_verts_le _,length_edges_le _,fun _ h => le_length_of_mem_verts h,
    fun _ h => le_length_of_mem_edges h⟩

theorem Small.edge (h : Small B G) (i : ℕ) :
    (G.endsN i).1 ≤ B ∧ (G.endsN i).2 ≤ B := by
  rw [MGraph.endsN,List.getD_eq_getElem?_getD]
  cases hi : G.edges[i]? with
  | some p => exact h.ends _ (List.mem_of_getElem? hi)
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem Small.vertex (h : Small B G) (b : Bool) (S : Ids) (i : ℕ) (hi : i ∈ side G S b) :
    i ≤ B := h.verts i (List.mem_filter.mp hi).1

theorem Small.hub (h : Small B G) (b : Bool) (S : Ids) :
    Poly.Cut.hub G S b ≤ B := by
  unfold Poly.Cut.hub
  have hs := h.vertex (!b) S
  generalize side G S (!b) = l at *
  cases l with
  | nil => exact Nat.zero_le _
  | cons a l => exact hs a List.mem_cons_self

theorem Small.pin (h : Small B G) (b : Bool) (S : Ids) (i : ℕ) :
    Poly.Cut.pin G S b i ≤ B := by
  unfold Poly.Cut.pin
  split
  · exact (h.edge _).1
  exact (h.edge _).2

theorem Small.next (h : Small B G) (hp : Split G S) (b : Bool) : Small B (child G S b) := by
  refine ⟨(hp.shrink b).le.trans h.n,(child_bound _ _ _).trans h.d,?_,?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with hh|hh
    · exact h.vertex _ _ _ hh
    split at hh
    · contradiction
    obtain rfl := List.mem_singleton.mp hh
    exact h.hub _ _
  intro p hp'
  rcases List.mem_append.mp hp' with hv|hv
  · simp only [virtuals] at hv
    split at hv
    · obtain rfl := List.mem_singleton.mp hv
      exact ⟨h.pin _ _ _,h.pin _ _ _⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨h.pin _ _ _,h.hub _ _⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  exact h.edge _

def graphSize (B : ℕ) := 2 * (B * (2*B+1)) + 1 + B * (6*B+3)
def wireSize (B : ℕ) := 2 * (2 * (B * (2*(B+B)+1)) + 1 + 21) + 1 + 21
def entrySize (B : ℕ) := 2 * (2 * graphSize B + 1 + B * (2*B+1)) + 1 + (2*1+1+wireSize B)

theorem Small.graph (h : Small B G) : (encMGraph G).length ≤ graphSize B := by
  rw [encMGraph_apply,length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (length_encList_unary_le _ h.verts h.n)) _)
    (length_encList_dart_le _ h.ends h.d)

theorem Small.wires (h : Small B G) (hp : Split G S) :
    (U (wire G S)).length ≤ wireSize B := by
  obtain ⟨hl,hw,he,hs⟩ := wire_ok hp
  have hh : (E (wire G S).2).length ≤ 21 := by
    rcases hs with hh|hh <;> rw [hh] <;> simp [E]
  have hm (i) (hi : i ∈ (wire G S).1.1) : i ≤ B+B :=
    (hw i hi).le.trans (Nat.add_le_add (h.next hp _).d (h.next hp _).d)
  rw [length_encPair,length_encPair,he]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (length_encList_unary_le _ hm (hl.le.trans h.d))) _) hh)) _) hh

theorem Small.job (h : Small B G) : (recordCode (Poly.Cut.job G)).length ≤ entrySize B := by
  have := h.graph
  rw [length_encPair,length_encPair,length_encPair,length_encBool]
  simp only [Poly.Cut.job,E,U,length_encPair,entrySize,wireSize]
  simp
  omega

theorem Small.join (h : Small B G) (hp : options G ≠ []) :
    (recordCode (Poly.Cut.join G (pick G))).length ≤ entrySize B := by
  have hh : pick G ∈ options G := by
    unfold pick
    cases he : options G with
    | nil => contradiction
    | cons a l => simp
  have hm : pick G ∈ shores G := by
    rcases List.mem_append.mp hh with h|h <;> exact (List.mem_filter.mp h).1
  obtain ⟨X,_,hX⟩ := List.mem_flatMap.mp hm
  obtain ⟨v,_,hv⟩ := List.mem_map.mp hX
  have hs : (pick G).Sublist G.verts := by rw [← hv]; exact MGraph.ball_sublist _
  have hl := length_encList_unary_le (pick G) (fun i hi => h.verts i (hs.subset hi))
    (hs.length_le.trans h.n)
  rw [length_encPair,length_encPair,length_encPair,length_encBool]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.graph) _) hl)) _)
    (Nat.add_le_add_left (h.wires (picked hp)) _)

end Poly.Cut
