import Poly.BlockProjection
import Poly.BlockProgram

/-! # Accounting with no loss at articulation vertices -/
namespace Poly.Block
open GraphicTSP Finset

def save (b : Entry) : ℝ := if 4 ≤ b.2.1.length then 4 else 2

def Realizes (H : MGraph) (b : Entry) (l : List ℕ) : Prop :=
  (∀ v ∈ H.verts, Even (H.degOf (H.mult l) v)) ∧
  ∀ e : H.Edge, e.val ∈ b.2.2 →
    H.Linked (fun d => 0 < H.mult l d) (H.ends e).1 (H.ends e).2

def InBudget (H : MGraph) (b : Entry) (l : List ℕ) (w : ℕ → ℝ) : Prop :=
  3 * (H.size (H.mult l) : ℝ) + save b ≤ 4 * (b.2.2.map w).sum

variable {H : MGraph} {bs : Entries} {r : ℕ} {f : Routine} {w : ℕ → ℝ}

theorem combine_even (hr : ∀ b ∈ bs, Realizes H b (f (H,b))) (v) (hv : v ∈ H.verts) :
    Even (H.degOf (H.mult (group f H bs)) v) := by
  induction bs with
  | nil => simp [mult_nil,MGraph.degOf]
  | cons b bs ih =>
    rw [mult_cons,MGraph.degOf_add]
    exact ((hr b List.mem_cons_self).1 _ hv).add (ih (fun a ha => hr a (List.mem_cons_of_mem _ ha)))

theorem included {b : Entry} (hm : b ∈ bs) (f : Routine) (e : H.Edge) :
    H.mult (f (H,b)) e ≤ H.mult (group f H bs) e := by
  induction bs with
  | nil => simp at hm
  | cons a as ih =>
    rw [mult_cons, Pi.add_apply]
    rcases List.mem_cons.mp hm with rfl|hm
    · omega
    exact (ih hm).trans (Nat.le_add_left _ _)

theorem combine_tour (hc : H.IsConnected) (hb : BlocksOK H r bs)
    (hr : ∀ b ∈ bs, Realizes H b (f (H,b))) :
    H.IsTour (H.mult (group f H bs)) := by
  refine ⟨combine_even hr,?_⟩
  intro u hu v hv
  refine MGraph.Linked.of_forall ?_ (hc u hu v hv)
  intro e _
  obtain ⟨b,hm,he⟩ := entry_of_index hb e.val e.isLt
  exact MGraph.Linked.mono (fun i hi => lt_of_lt_of_le hi (included hm f i)) ((hr b hm).2 e he)

theorem combine_bound (hr : ∀ b ∈ bs, InBudget H b (f (H,b)) w) :
    3 * (H.size (H.mult (group f H bs)) : ℝ) + (bs.map save).sum ≤
    4 * ((bs.flatMap (fun b => b.2.2)).map w).sum := by
  induction bs with
  | nil => simp [mult_nil]
  | cons b bs ih =>
    have ht := ih (fun a ha => hr a (List.mem_cons_of_mem _ ha))
    have h := hr b List.mem_cons_self
    unfold InBudget at h
    rw [mult_cons,MGraph.size_add,Nat.cast_add,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append]
    linarith

theorem saves (h : 4 ≤ H.card) (hb : BlocksOK H r bs) :
    4 ≤ (bs.map save).sum := by
  have hs := hb.2.2.1.length_eq
  have hl : 3 ≤ (H.verts.erase r).length := by
    have := List.le_length_erase (a:=r) (l:=H.verts)
    unfold MGraph.card at h
    omega
  have h₂ (b : Entry) : 2 ≤ save b := by unfold save; split <;> norm_num
  match bs with
  | [] => simp at hs; omega
  | [b] =>
    simp at hs
    have hmem := (hb.1 b List.mem_cons_self).1
    rw [List.length_erase_of_mem hmem] at hs
    simp [save, show 4 ≤ b.2.1.length by omega]
  | b::a::bs =>
    have hn : 0 ≤ (bs.map save).sum := List.sum_nonneg fun x hx => by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
      linarith [h₂ v]
    simp only [List.map_cons,List.sum_cons]
    linarith [h₂ b,h₂ a]

end Poly.Block
