import Poly.BipolarFront
namespace Poly.Bipolar
open Poly.Layout Poly.Trim Gap Finset
variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {p : Task} {I : V → ℕ} {s t x y z : V} {l : List ℕ}


theorem past_zero (p : Task) : past p 0 = start p := rfl
theorem past_succ (p : Task) (k : ℕ) : past p (k+1) = advance p (past p k) k := by
  simp [past,List.range_succ]

theorem past_sub (p : Task) (k : ℕ) : past p k ⊆ p.2 := by
  cases k with
  | zero => exact List.filter_sublist.subset
  | succ k => rw [past_succ]; exact List.filter_sublist.subset

theorem past_step (p : Task) (k : ℕ) {i : ℕ} :
    i ∈ past p (k+1) ↔ i ∈ p.2 ∧
      (i ∈ past p k ∨ i = (options p (past p k)).headD p.1.2.2) := by
  rw [past_succ]
  simp [advance]

theorem monotone (p : Task) {k l : ℕ} (h : k ≤ l) : past p k ⊆ past p l := by
  induction h with
  | refl => exact List.Subset.refl _
  | @step k _ ih =>
    exact fun _ hx => (past_step p k).mpr ⟨past_sub p k (ih hx),.inl (ih hx)⟩


def take (p : Task) (k : ℕ) := (options p (past p k)).headD p.1.2.2

namespace Fits
variable (f : Fits I H s t p)
include f

theorem first_step (x : V) : I x ∈ past p 0 ↔ x = s := by
  simp [past_zero,start,← f.first,f.graph.named,f.graph.inj.eq_iff]

theorem root_mem (k : ℕ) : I s ∈ past p k :=
  monotone p (Nat.zero_le k) ((f.first_step s).mpr rfl)

theorem next_iff (k : ℕ) (v : V) :
    I v ∈ past p (k+1) ↔ I v ∈ past p k ∨ I v = take p k :=
  (past_step p k).trans (and_iff_right (f.graph.named _))

theorem turn (k : ℕ) (h : Future I p (past p k)) (ht : I t ∉ past p k) :
    (∃ a, I a = take p k ∧ Border H I (past p k) t a ∧
      Future I p (past p (k+1))) ∨
      (take p k = I t ∧ ∀ i, I i ∉ past p k → i = t) := by
  by_cases he : ∃ x, I x ∈ options p (past p k)
  · obtain ⟨x,hx⟩ := he
    have hi : take p k ∈ options p (past p k) := head_witness _ ⟨_,hx⟩
    obtain ⟨a,ha⟩ := (f.graph.names _).mp (rest_sub _ _ (List.mem_filter.mp hi).1)
    obtain ⟨hb,hc⟩ := (f.safe (past_sub p k)).mp (ha.symm ▸ hi)
    refine .inl ⟨a,ha,hb,?_⟩
    have hu : rest p (past p (k+1)) = afterV p (past p k) (I a) := by
      unfold rest afterV rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro i hm
      obtain ⟨v,rfl⟩ := (f.graph.names i).mp hm
      apply Bool.eq_iff_iff.mpr
      simp [f.next_iff,ha,and_comm]
    intro v hv
    rw [hu]
    rw [f.next_iff,← ha] at hv
    exact hc v (fun h => hv (.inl h)) (fun h => hv (.inr (congrArg I h)))
  right
  have hh : options p (past p k) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨v,rfl⟩ := (f.graph.names i).mp (rest_sub _ _ (List.mem_filter.mp hi).1)
    exact he ⟨_,hi⟩
  refine ⟨by simp [take,hh,f.last],?_⟩
  intro i hi
  by_contra hn
  obtain ⟨j,hj⟩ := f.candidate h (f.root_mem k) ht (past_sub _ _) hi hn
  simp [hh] at hj

theorem pending (k : ℕ) (hx : I x ∉ past p k) :
    Future I p (past p k) ∧ I t ∉ past p k := by
  induction k with
  | zero => exact ⟨f.base,mt (f.first_step _).mp f.ne.symm⟩
  | succ k ih =>
    rw [f.next_iff] at hx
    obtain ⟨h,ht⟩ := ih (fun e => hx (.inl e))
    rcases f.turn k h ht with ⟨a,ha,hb,hc⟩|⟨ha,hb⟩
    · refine ⟨hc,?_⟩
      rw [f.next_iff,← ha]
      exact fun h => hb.2.1 (f.graph.inj (h.resolve_left ht).symm)
    exact (hx (.inr ((congrArg I (hb x (fun e => hx (.inl e)))).trans ha.symm))).elim

theorem picked (k : ℕ) (hx : I x ∉ past p k) :
    ∃ a, I a = take p k ∧ I a ∉ past p k := by
  obtain ⟨h,ht⟩ := f.pending k hx
  rcases f.turn k h ht with ⟨a,ha,hb,_⟩|⟨ha,_⟩
  · exact ⟨_,ha,hb.1⟩
  exact ⟨_,ha.symm,ht⟩

end Fits
end Poly.Bipolar
