import Gap.SourceContract

/-! Degree and connectivity of the contracted graph, and conservation
of multiplicities upon lifting a symmetric matrix. -/
noncomputable section
namespace Gap.Source.Minimal
open Finset Slots Shore Blocks Replacement
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p x i j : V} {S : Finset V}
variable (h : Minimal G p x S)
include h

theorem cut_all (A : Finset V) (B : Finset (Outer S)) (he : ∀ j, j ∈ A ↔ proj S j ∈ B)
    {M : Outer S → Outer S → ℕ} (hs : ∀ i j, M i j = M j i)
    (hz : ∀ u v, ¬ (graph G S).Adj u v → M u v = 0) :
    Gap.cut (restore G S M) A = Gap.cut M B := by
  by_cases hb : none ∈ B
  · rw [← cut_symm (restore_symm hs),← cut_symm hs B]
    exact h.lift_cut _ _ (fun j => by simp [he]) (by simp [hb]) hz
  exact h.lift_cut _ _ he hb hz

theorem transfer (A : Finset V) (B : Finset (Outer S)) (he : ∀ j, j ∈ A ↔ proj S j ∈ B) :
    d G A = d (graph G S) B := by
  have hf := h.cut_all A B he (M:=m (graph G S))
    (fun i j => by simp [m,(graph G S).adj_comm i j]) (fun _ _ hi => ite_eq_right hi)
  apply Eq.trans _ hf
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  unfold restore
  by_cases ha : G.Adj i j
  · have hn : proj S i ≠ proj S j :=
      fun eq => (mem_compl.mp hj) ((he j).mpr (eq ▸ (he i).mp hi))
    have hb : (graph G S).Adj (proj S i) (proj S j) := ⟨hn,i,j,ha,rfl,rfl⟩
    simp [m,ha,hb]
  simp [ha,m]

theorem ordinary (hi : i ∉ S) : (neigh (graph G S) (proj S i)).card = (neigh G i).card := by
  rw [← Shore.singleton,← Shore.singleton]
  exact (h.transfer _ _ (fun j => by simp [eq_comm,same hi])).symm

theorem hub_degree : (neigh (graph G S) none).card = d G S := by
  rw [← Shore.singleton]
  exact (h.transfer _ _ (fun j => by simp)).symm

theorem sub : Subcubic (graph G S) := by
  rintro (_|i)
  · change (neigh (graph G S) none).card ≤ 3
    rw [h.hub_degree]
    have := h.cap
    unfold capacity at this
    omega
  change (neigh (graph G S) (some i)).card ≤ 3
  rw [← proj_some i,h.ordinary (mem_compl.mp i.property)]
  exact h.piece.subcubic _

theorem connected : TwoConnected (graph G S) := by
  apply Shore.nonseparable _ h.sub
  intro B i _ hi j _ hj
  obtain ⟨u,rfl⟩ := h.onto i
  obtain ⟨v,rfl⟩ := h.onto j
  let A := univ.filter (fun i => proj S i ∈ B)
  have he (i) : i ∈ A ↔ proj S i ∈ B := by simp [A]
  rw [← h.transfer A B he]
  exact h.piece.base A u (mem_univ _) ((he _).mpr hi) v (mem_univ _) (mt (he _).mp hj)

variable {M : Outer S → Outer S → ℕ}

theorem row_total (hm : Physical (graph G S) M) :
    (∑ i ∈ S, deg (restore G S M) i) = deg M none := by
  have hf := h.cut_all S {none} (fun i => by simp) hm.symm hm.supp
  have eq : Gap.cut M {none} = deg M none := by
    rw [Gap.cut,sum_singleton]
    apply sum_subset (subset_univ _)
    intro v _ hv
    have hv' : v = none := by simpa using hv
    subst v
    exact hm.supp _ _ (by simp)
  rw [← eq,← hf]
  apply sum_congr rfl
  intro i hi
  symm
  apply sum_subset (subset_univ _)
  intro j _ hj
  have hj' : j ∈ S := by simpa using hj
  simp [restore,(proj_eq _ _).mpr hi,(proj_eq _ _).mpr hj',hm.supp none none (by simp)]

theorem total_lift (hm : Physical (graph G S) M) :
    (∑ i, deg (restore G S M) i) = ∑ i, deg M i := by
  rw [← sum_add_sum_compl S,h.row_total hm,Fintype.sum_option]
  congr 1
  have hs := sum_attach Sᶜ (deg (restore G S M))
  rw [← hs,attach_eq_univ]
  exact sum_congr rfl fun i _ => (h.lift_deg (mem_compl.mp i.property) hm.supp).trans
    (congrArg (deg M) (proj_some i))

end Gap.Source.Minimal
