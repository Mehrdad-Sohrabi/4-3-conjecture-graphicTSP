import Poly.LayoutGrowth

namespace Poly.Layout.Growth
open Trim Gap Finset

variable {V : Type} [Fintype V] [DecidableEq V] {H F : SimpleGraph V}
    {p : Data} {I : V → ℕ} {r : V} {s : List ℕ} {A : Rows} {x y : V}

structure Fits (I : V → ℕ) (H F : SimpleGraph V) (r : V) (p : Data) : Prop where
  host : Read I p.2 p.1.1 H
  fixed : Read I p.2 p.1.2.1 F
  root : I r = p.1.2.2
  sub : F ≤ H
  conn : H.Connected
  forest : Forest.Acyclic F

theorem best_first {α : Type} {s t : List α} {i : α} (h : ∃ a ∈ s, True) :
    (s ++ t).headD i ∈ s := by
  cases s with
  | nil => simp at h
  | cons => simp

theorem past_zero (p : Data) : past p 0 = start p := rfl
theorem past_succ (p : Data) (k : ℕ) : past p (k+1) = advance p (past p k) k := by
  simp [past,List.range_succ]

theorem past_sub (p : Data) (k : ℕ) : past p k ⊆ p.2 := by
  cases k with
  | zero => exact List.filter_sublist.subset
  | succ k => rw [past_succ]; exact List.filter_sublist.subset

theorem past_step (p : Data) (k : ℕ) {i : ℕ} :
    i ∈ past p (k+1) ↔ i ∈ p.2 ∧
      (i ∈ past p k ∨ i = (options p (past p k)).headD p.1.2.2) := by
  rw [past_succ]
  simp [advance]

theorem monotone (p : Data) {k l : ℕ} (h : k ≤ l) : past p k ⊆ past p l := by
  induction h with
  | refl => exact List.Subset.refl _
  | @step k _ ih =>
    exact fun _ hx => (past_step p k).mpr ⟨past_sub p k (ih hx),.inl (ih hx)⟩

theorem chosen_mem (h : Read I p.2 A H) (hs : s ⊆ p.2) :
    I x ∈ candidates p s A ↔ I x ∉ s ∧ ∃ y, I y ∈ s ∧ H.Adj x y := by
  simp only [candidates,List.mem_filter,h.named,true_and,Bool.and_eq_true,populated,earlier]
  constructor
  · rintro ⟨hx,j,hj,he⟩
    obtain ⟨v,rfl⟩ := (h.names j).mp (hs hj)
    exact ⟨by simpa using hx,v,hj,(h.adj x v).mp (List.contains_iff_mem.mp he)⟩
  rintro ⟨hx,y,hy,he⟩
  exact ⟨by simpa using hx,I y,hy,List.contains_iff_mem.mpr ((h.adj x y).mpr he)⟩

namespace Fits
variable (h : Fits I H F r p)
include h

theorem root_mem (k : ℕ) : I r ∈ past p k :=
  monotone p (Nat.zero_le k)
    (List.mem_filter.mpr ⟨h.host.named r,beq_iff_eq.mpr h.root⟩)

theorem can_step (k : ℕ) (hne : decode I (past p k) ≠ univ) :
    (options p (past p k)).headD p.1.2.2 ∈ options p (past p k) := by
  obtain ⟨i,hi,j,hj,he⟩ := Forest.crossing h.conn (in_decode.mpr (h.root_mem k)) hne
  have hh : I j ∈ candidates p (past p k) p.1.1 :=
    (chosen_mem h.host (past_sub _ _)).mpr ⟨mt in_decode.mpr hj,i,in_decode.mp hi,he.symm⟩
  exact head_witness _ ⟨_,List.mem_append.mpr (.inr hh)⟩

theorem progress (k : ℕ) :
    decode I (past p k) = univ ∨ k < (decode I (past p k)).card := by
  induction k with
  | zero => exact .inr (card_pos.mpr ⟨r,in_decode.mpr (h.root_mem 0)⟩)
  | succ k ih =>
    have hsub : decode I (past p k) ⊆ decode I (past p (k+1)) :=
      fun _ hx => in_decode.mpr (monotone _ (Nat.le_succ k) (in_decode.mp hx))
    by_cases he : decode I (past p k) = univ
    · exact .inl (eq_univ_of_forall fun v => hsub (he.symm ▸ mem_univ v))
    let i := (options p (past p k)).headD p.1.2.2
    have hh : i ∈ p.2 ∧ i ∉ past p k := by
      have hm := h.can_step k he
      rcases List.mem_append.mp hm with hm|hm <;>
        exact ⟨(List.mem_filter.mp hm).1,by
          simpa [i] using (Bool.and_eq_true _ _).mp (List.mem_filter.mp hm).2 |>.1⟩
    obtain ⟨v,hv⟩ := (h.host.names _).mp hh.1
    have hm : v ∈ decode I (past p (k+1)) :=
      in_decode.mpr ((past_step _ _).mpr ⟨h.host.named v,.inr hv⟩)
    have hn : v ∉ decode I (past p k) := fun hh' => hh.2 (hv ▸ in_decode.mp hh')
    have hlt := card_lt_card (show decode I (past p k) ⊂ decode I (past p (k+1)) from
      ⟨hsub,fun h' => hn (h' hm)⟩)
    exact .inr (lt_of_le_of_lt (Nat.succ_le_of_lt (ih.resolve_left he)) hlt)

theorem complete (x : V) : I x ∈ past p p.2.length := by
  have le : Fintype.card V ≤ p.2.length := by
    have he : Function.Injective (fun v : V => (⟨I v,List.mem_toFinset.mpr (h.host.named v)⟩ :
        ↥p.2.toFinset)) := fun _ _ hx => h.host.inj (congrArg Subtype.val hx)
    have ht := Fintype.card_le_of_injective _ he
    rw [Fintype.card_coe] at ht
    exact ht.trans (List.toFinset_card_le _)
  rcases h.progress p.2.length with ha|ha
  · exact in_decode.mp (ha.symm ▸ mem_univ x)
  exact (not_lt_of_ge ((card_le_univ _).trans le) ha).elim

theorem rank_props (x : V) :
    I x ∈ past p (rank p (I x)) ∧ ∀ k, I x ∈ past p k → rank p (I x) ≤ k := by
  let s := (List.range (p.2.length + 1)).filter fun k => (past p k).contains (I x)
  have hm : p.2.length ∈ s := List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_self _),
    List.contains_iff_mem.mpr (h.complete x)⟩
  have hh : s.headD 0 ∈ s := head_witness _ ⟨_,hm⟩
  refine ⟨List.contains_iff_mem.mp (List.mem_filter.mp hh).2,?_⟩
  intro k hk
  have mono : s.Pairwise (· < ·) := List.pairwise_lt_range.sublist List.filter_sublist
  change s.headD 0 ≤ k
  by_cases hle : k ≤ p.2.length
  · have hk' : k ∈ s := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),List.contains_iff_mem.mpr hk⟩
    cases hs : s with
    | nil => simp [hs] at hk'
    | cons j js =>
      rw [hs] at hk' mono
      simp only [List.headD_cons]
      rcases List.mem_cons.mp hk' with rfl|h'
      · exact le_rfl
      exact ((List.pairwise_cons.mp mono).1 k h').le
  have hl : s.headD 0 < p.2.length + 1 := List.mem_range.mp (List.mem_filter.mp hh).1
  omega

end Fits
end Poly.Layout.Growth
