import GraphicTSP.Found.Graph.Blocks
import Poly.Finish

/-! # The cut projection for the actual BSS rooted block decomposition
When a leaf block is removed, its non-attachment vertices occur in
no later block. Consequently every bipartition of the vertices of
any one block extends to the whole graph without cutting other blocks.
-/
namespace Poly.Block
open GraphicTSP Finset

abbrev Entry := ℕ × List ℕ × List ℕ
abbrev Entries := List Entry
variable {H : MGraph} {bs : Entries} {r : ℕ}

def Before (a b : Entry) := ∀ v ∈ a.2.1, v ≠ a.1 → v ∉ b.2.1

theorem before (hw : H.WF) (hb : BlocksOK H r bs) : bs.Pairwise Before := by
  obtain ⟨_,_,hv,_,ho⟩ := hb
  have hn := hv.nodup_iff.mpr (hw.nodup.erase _)
  have hp := (List.nodup_flatMap.mp hn).2
  rw [List.pairwise_iff_getElem] at hp ⊢
  intro i j hi hj hij v ha hv' h
  have hvb : v ≠ bs[j].1 := by
    rintro rfl
    exact (Nat.not_lt_of_ge hij.le) (ho i j hi hj ha hv')
  exact hp i j hi hj hij ((List.mem_erase_of_ne hv').mpr ha) ((List.mem_erase_of_ne hvb).mpr h)

def Constant (p : ℕ → Prop) (a : Entry) : Prop := ∀ v ∈ a.2.1, p v ↔ p a.1

theorem extend (hp : bs.Pairwise Before) (ha : ∀ a ∈ bs, a.1 ∈ a.2.1)
    (b : Entry) (hm : b ∈ bs) (s : ℕ → Prop) :
    ∃ p : ℕ → Prop, (∀ v ∈ b.2.1, p v ↔ s v) ∧ ∀ a ∈ bs, a ≠ b → Constant p a := by
  induction bs with
  | nil => simp at hm
  | cons a bs ih =>
    obtain ⟨hsep,hp⟩ := List.pairwise_cons.mp hp
    have ht (f) (hf : f ∈ bs) := ha f (List.mem_cons_of_mem _ hf)
    rcases List.mem_cons.mp hm with he|hm
    · subst b
      let p := fun v => if v ∈ a.2.1 then s v else s a.1
      refine ⟨p,fun v hv => by simp [p,hv],?_⟩
      intro f hf hne
      have hm := (List.mem_cons.mp hf).resolve_left hne
      have eq (v) (hv : v ∈ f.2.1) : p v ↔ s a.1 := by
        by_cases hh : v = a.1
        · simp [p,hh]
        have hn : v ∉ a.2.1 := fun h => hsep f hm v h hh hv
        simp [p,hn]
      exact fun v hv => (eq v hv).trans (eq _ (ht f hm)).symm
    · obtain ⟨p,he,hc⟩ := ih hp ht hm
      let q := fun v => if v ∈ a.2.1 then p a.1 else p v
      have eq (f) (hf : f ∈ bs) (v) (hv : v ∈ f.2.1) : q v ↔ p v := by
        by_cases hh : v = a.1
        · simp [q,hh]
        have hn : v ∉ a.2.1 := fun h => hsep f hf v h hh hv
        simp [q,hn]
      refine ⟨q,fun v hv => (eq b hm v hv).trans (he v hv),?_⟩
      intro f hf hne v hv
      rcases List.mem_cons.mp hf with rfl|hf
      · simp [q,hv]
      exact (eq f hf v hv).trans ((hc f hf hne v hv).trans (eq f hf _ (ht f hf)).symm)

end Poly.Block
