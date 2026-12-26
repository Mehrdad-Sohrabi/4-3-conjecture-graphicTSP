import Gap.SourceLeafPiece
import Gap.ReplacementPrice

/-! Reinsert an inner two-terminal multigraph sharing one vertex
with the outer graph. The edge xc inherits the exact multiplicity
of the virtual edge. This preserves all lengths except for the cost
of the inner state itself. -/
noncomputable section
namespace Gap.Source.Leaf
open Finset Slots Blocks Replacement
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p a c x : V} {C Y : Finset V}
local notation "W" => (insert p Y)
local notation "K" => (part G W)


def glue (M : ↥Yᶜ → ↥Yᶜ → ℕ) (n : ↥W → ↥W → ℕ) (c x : V) (k : ℕ) :=
  link (extend M + extend n) c x k

theorem degree_glue (M : ↥Yᶜ → ↥Yᶜ → ℕ) (n : ↥W → ↥W → ℕ) (c x : V) (k : ℕ) (i : V) :
    deg (glue M n c x k) i = deg (extend M) i + deg (extend n) i +
      (if i = c then k else 0) + (if i = x then k else 0) := by
  rw [glue,link_deg]
  simp [deg,sum_add_distrib]

variable (h : Leaf G p c x Y)
include h

theorem price (M : ↥Yᶜ → ↥Yᶜ → ℕ) (n : ↥W → ↥W → ℕ) (k : ℕ) :
    length (glue M n c x k) = length (link M h.top h.start k) + length n := by
  have hd (i : V) : deg (extend M + extend n) i = deg (extend M) i + deg (extend n) i :=
    by simp [deg, sum_add_distrib]
  rw [glue,link_length,link_length]
  simp only [length,hd,sum_add_distrib,total_extend,Nat.cast_add]
  ring

theorem connected {M : ↥Yᶜ → ↥Yᶜ → ℕ} {n : ↥W → ↥W → ℕ} {k : ℕ} (hm : Physical h.outside (link M h.top h.start k))
    (hn : Physical K n) (S : Finset V) (hs : S.Nonempty) (hne : S ≠ univ) :
    0 < Gap.cut (glue M n c x k) S := by
  have eq : Gap.cut (glue M n c x k) S =
      Gap.cut M (shore Yᶜ S) + Gap.cut n (shore W S) + if c ∈ S ↔ x ∈ S then 0 else k := by
    rw [glue,Adjacent.cut_link,← cut_extend,← cut_extend]
    simp [Gap.cut,sum_add_distrib]
  rw [eq]
  by_cases hi : (shore W S).Nonempty ∧ shore W S ≠ univ
  · have := hn.conn _ hi.1 hi.2
    omega
  have same (i : V) (hi' : i ∈ W) : i ∈ S ↔ p ∈ S := by
    have either : shore W S = ∅ ∨ shore W S = univ := by
      rw [← not_nonempty_iff_eq_empty]
      tauto
    have hi' := mem_shore (S:=S) (i := (⟨i,hi'⟩ : ↥W))
    have hp := mem_shore (S:=S) (i := port p Y)
    change port p Y ∈ shore W S ↔ p ∈ S at hp
    rw [← hp,← hi']
    rcases either with he|he <;> simp only [he,mem_univ,notMem_empty]
  have out (i : V) : ∃ j : ↥Yᶜ, (j ∈ shore Yᶜ S ↔ i ∈ S) := by
    by_cases hy : i ∈ Y
    · exact ⟨h.top,(mem_shore).trans (same i (mem_insert_of_mem hy)).symm⟩
    exact ⟨⟨i,mem_compl.mpr hy⟩,mem_shore⟩
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := out i
  obtain ⟨i',hi'⟩ : ∃ i', i' ∉ S := by by_contra! hh; exact hne (eq_univ_of_forall hh)
  obtain ⟨j',hj'⟩ := out i'
  have hc := hm.conn (shore Yᶜ S) ⟨j,hj.mpr hi⟩
    (fun he => hi' (hj'.mp (by rw [he]; simp)))
  simp only [Adjacent.cut_link,mem_shore] at hc
  change 0 < Gap.cut M (shore Yᶜ S) + if p ∈ S ↔ c ∈ S then 0 else k at hc
  have hiff : (c ∈ S ↔ x ∈ S) ↔ (p ∈ S ↔ c ∈ S) := by
    have := same x (mem_insert_of_mem h.after); tauto
  simp only [hiff]
  omega

theorem physical {M : ↥Yᶜ → ↥Yᶜ → ℕ} {n : ↥W → ↥W → ℕ} {k : ℕ} (hm : Physical h.outside (link M h.top h.start k)) (hz : M h.top h.start = 0)
    (hn : Physical K n) : Physical G (glue M n c x k) := by
  have hs := (Adjacent.sym_iff _ _ _ _).mp hm.symm
  have supp (i j : ↥Yᶜ) (he : ¬ G.Adj i.val j.val) : M i j = 0 := by
    by_cases hh : h.outside.Adj i j
    · rcases hh with hh|⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact (he hh).elim
      · rwa [show i = h.top from Subtype.ext h₁,show j = h.start from Subtype.ext h₂]
      rwa [hs,show i = h.start from Subtype.ext h₁,show j = h.top from Subtype.ext h₂]
    exact (Adjacent.supp_iff _ h.virtual _).mp hm.supp _ _ hh
  refine ⟨(Adjacent.sym_iff _ _ _ _).mpr ?_,(Adjacent.supp_iff _ h.head _).mpr ?_,
    h.connected hm hn⟩
  · intro i j
    simp only [Pi.add_apply,extend]
    split_ifs <;> simp [hs,hn.symm]
  intro i j he
  have hm' : extend M i j = 0 := by
    unfold extend
    split_ifs
    · exact supp _ _ he
    all_goals rfl
  have hn' : extend n i j = 0 := by
    unfold extend
    split_ifs
    · exact hn.supp _ _ he
    all_goals rfl
  simp [hm',hn']

end Gap.Source.Leaf
