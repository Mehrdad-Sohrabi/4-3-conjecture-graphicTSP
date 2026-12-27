import Poly.CutShape
import Poly.CutWidth
/-! # Edge accounting on a retained shore -/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
open Finset
variable {G : MGraph} {A T : Finset ℕ} {S : Ids} {k : ℕ}
variable {b : Bool} {i v : ℕ}

def fee (A : Finset ℕ) (e : ℕ × ℕ) : ℕ :=
  if (e.1 ∈ A ↔ e.2 ∈ A) then 0 else 1

def cost (A : Finset ℕ) (L : List (ℕ × ℕ)) := (L.map (fee A)).sum

def count (A : Finset ℕ) (V : Ids) :=
  (V.map fun v => if v ∈ A then 1 else 0).sum

def kept (G : MGraph) (S : Ids) (b : Bool) :=
  (localIds G S b).map G.endsN

def pins (G : MGraph) (S : Ids) (b : Bool) :=
  (cuts G S).map (pin G S b)

def Uset (G : MGraph) (S : Ids) (b : Bool) := (side G S b).toFinset

theorem delta_cost (G : MGraph) (A : Finset ℕ) :
    (delta G A).card = cost A G.edges := by
  have he : G.edges = List.ofFn G.ends := by
    apply List.ext_getElem <;> simp [MGraph.ends]
  unfold cost
  conv => rhs; rw [he,List.map_ofFn,List.sum_ofFn]
  rw [delta,card_filter]
  apply sum_congr rfl
  intro e _
  simp only [Function.comp_apply,fee]
  split_ifs <;> tauto

theorem ids_ends (G : MGraph) : (ids G).map G.endsN = G.edges := by
  apply List.ext_getElem
  · simp [ids]
  intro i _ hi
  simp only [ids,List.getElem_map,List.getElem_range,MGraph.endsN]
  exact List.getD_eq_getElem _ _ hi

@[simp] theorem in_U : v ∈ Uset G S b ↔ v ∈ G.verts ∧ S.contains v = b := by
  simp [Uset,side]

theorem opposite_side (G : MGraph) (S : Ids) (b : Bool) :
    Uset G S (!b) = G.verts.toFinset \ Uset G S b := by
  ext i
  simp only [in_U,mem_sdiff,List.mem_toFinset]
  cases S.contains i <;> cases b <;> simp

theorem listed_ends (hw : G.WF) (hi : i ∈ ids G) :
    (G.endsN i).1 ∈ G.verts ∧ (G.endsN i).2 ∈ G.verts ∧ (G.endsN i).1 ≠ (G.endsN i).2 := by
  apply hw.2
  rw [← ids_ends G]
  exact List.mem_map.mpr ⟨i,hi,rfl⟩

theorem kept_ok (hw : G.WF) {e : ℕ × ℕ} (he : e ∈ kept G S b) :
    e.1 ∈ Uset G S b ∧ e.2 ∈ Uset G S b ∧ e.1 ≠ e.2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  obtain ⟨hl,hr,hn⟩ := listed_ends hw (List.mem_filter.mp hi).1
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hi).2
  exact ⟨in_U.mpr ⟨hl,beq_iff_eq.mp h₁⟩,in_U.mpr ⟨hr,beq_iff_eq.mp h₂⟩,hn⟩

theorem pins_ok (hw : G.WF) (hv : v ∈ pins G S b) : v ∈ Uset G S b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hl,hr,_⟩ := listed_ends hw (List.mem_filter.mp hi).1
  have hc := (List.mem_filter.mp hi).2
  unfold cross at hc
  apply in_U.mpr
  unfold pin
  split
  next h => exact ⟨hl,beq_iff_eq.mp h⟩
  next h =>
    refine ⟨hr,?_⟩
    revert h hc
    cases S.contains (G.endsN i).1 <;> cases S.contains (G.endsN i).2 <;> cases b <;> decide

theorem account (hs : A ⊆ Uset G S b) :
    (delta G A).card = cost A (kept G S b) + count A (pins G S b) := by
  rw [delta_cost]
  have ha (i : ℕ) (hi : i ∈ A) : S.contains i = b := (in_U.mp (hs hi)).2
  conv => lhs; rw [← ids_ends G]
  have hm (f : ℕ → ℕ) (p : ℕ → Bool) (l : List ℕ) :
      ((l.filter p).map f).sum = (l.map (fun i => if p i then f i else 0)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => by_cases h : p i <;> simp [h,ih]
  simp only [kept,pins,cost,count,List.map_map,localIds,cuts,hm,← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have hf := ha (G.endsN i).1
  have hg := ha (G.endsN i).2
  simp only [Function.comp_apply,fee,pin,cross]
  cases b <;> by_cases he : S.contains (G.endsN i).1 = true <;>
    by_cases hd : S.contains (G.endsN i).2 = true <;>
    simp at hf hg he hd ⊢ <;> split_ifs <;> grind

end Poly.Cut
