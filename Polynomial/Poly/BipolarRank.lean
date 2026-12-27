import Poly.BipolarSteps
namespace Poly.Bipolar
open Poly.Layout Poly.Trim Gap Finset
variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {p : Task} {I : V → ℕ} {s t x y z : V} {l : List ℕ}

namespace Fits
variable (h : Fits I H s t p)
include h

theorem progress (k : ℕ) :
    decode I (past p k) = univ ∨ k < (decode I (past p k)).card := by
  induction k with
  | zero => exact .inr (card_pos.mpr ⟨s,in_decode.mpr (h.root_mem 0)⟩)
  | succ k ih =>
    have hsub : decode I (past p k) ⊆ decode I (past p (k+1)) :=
      fun _ hx => in_decode.mpr (monotone _ (Nat.le_succ k) (in_decode.mp hx))
    by_cases he : decode I (past p k) = univ
    · exact .inl (eq_univ_of_forall fun v => hsub (he.symm ▸ mem_univ v))
    have hx : ∃ x, I x ∉ past p k := by
      by_contra! hn
      exact he (eq_univ_of_forall fun v => in_decode.mpr (hn v))
    obtain ⟨x,hx⟩ := hx
    obtain ⟨v,hv,hnv⟩ := h.picked k hx
    have hm : v ∈ decode I (past p (k+1)) :=
      in_decode.mpr ((h.next_iff _ _).mpr (.inr hv))
    have hn : v ∉ decode I (past p k) := mt in_decode.mp hnv
    have hlt := card_lt_card (show decode I (past p k) ⊂ decode I (past p (k+1)) from
      ⟨hsub,fun h' => hn (h' hm)⟩)
    exact .inr (lt_of_le_of_lt (Nat.succ_le_of_lt (ih.resolve_left he)) hlt)

theorem complete (x : V) : I x ∈ past p p.2.length := by
  have le : Fintype.card V ≤ p.2.length := by
    have he : Function.Injective (fun v : V => (⟨I v,List.mem_toFinset.mpr (h.graph.named v)⟩ :
        ↥p.2.toFinset)) := fun _ _ hx => h.graph.inj (congrArg Subtype.val hx)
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

theorem numbered (k : ℕ) (v : V) : I v ∈ past p k ↔ rank p (I v) ≤ k :=
  ⟨(h.rank_props v).2 k,fun hle => monotone _ hle (h.rank_props v).1⟩

theorem zero (v : V) : rank p (I v) = 0 ↔ v = s := by
  simpa only [h.numbered,Nat.le_zero] using h.first_step v

theorem chosen {v : V} {k : ℕ} (hv : rank p (I v) = k+1) : I v = take p k :=
  ((h.next_iff k v).mp ((h.numbered _ _).mpr hv.le)).resolve_left
    (mt (h.numbered _ _).mp (by omega))

theorem inj : Function.Injective (fun v => rank p (I v)) := by
  intro i j he
  change rank p (I i) = rank p (I j) at he
  cases hh : rank p (I j) with
  | zero => exact ((h.zero i).mp (he.trans hh)).trans ((h.zero j).mp hh).symm
  | succ k => exact h.graph.inj ((h.chosen (he.trans hh)).trans (h.chosen hh).symm)

end Fits
end Poly.Bipolar
