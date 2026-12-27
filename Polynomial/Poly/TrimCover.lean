import Poly.TrimPass
import Poly.TrimTime

/-! The output marks of the list machine give a valid Gap.Cover with the
same unit graph, remaining half-edges, and payment set as the preparation. -/
namespace Poly.Trim
open GraphicTSP Gap Gap.Slots Finset

variable {n : ℕ} {U F G : SimpleGraph (Fin n)} {A B : Rows} {x : Fin n → Fin n → ℝ}

theorem finish_spec {y : SetUp} (hy : Ready U F y) :
    let m := marks n (finish (y,List.range n))
    Good U F m ∧ ∀ S, Closed m S → ∀ i ∈ S, (neigh U i).card = 2 := by
  have he : marks n (choose y (List.range n)) = marks n y.1 := by
    ext i j
    rw [choose_mark hy,ite_eq_left (List.mem_range.mpr i.isLt)]
  obtain ⟨hg,hh⟩ := pass hy (List.range n) (List.Subset.refl _) (valid_range n)
    (by rw [he]; exact hy.full)
  refine ⟨hg,fun S hS i hi => le_antisymm ((hh S hS).2 i hi (List.mem_range.mpr i.isLt)) ?_⟩
  rw [← (hS i hi).1]
  exact card_le_card (Subset.trans (filter_subset _ _) (hg.1.subset i))

theorem run_spec (hu : Codes A U) (hf : Codes B F) (hb : Clean n B)
    (hd : DegreeTwo F) (h2 : SafeTwo U F (capacity F)) :
    let m := marks n (run (A,B))
    Good U F m ∧ ∀ S, Closed m S → ∀ i ∈ S, (neigh U i).card = 2 := by
  have h := finish_spec (ready hu hf hb hd h2)
  rw [run,show (start (A,B)).2 = List.range n by simp [start,hu.1]]
  exact h

theorem as_cover (D : Prepared G x) (hx : Feasible G x)
    (hu : Codes A D.U) (hf : Codes B D.F) (hb : Clean n B) :
    ∃ C : Cover G, C.F = D.F ∧ C.U = D.U ∧ C.P = D.P ∧ C.m = marks n (run (A,B)) ∧
      (C.defect : ℝ) ≤ D.budget := by
  classical
  have hd : DegreeTwo D.F := fun v => by rcases D.rings.degrees v with h|h <;> omega
  obtain ⟨⟨hm,hfree⟩,hs⟩ := run_spec hu hf hb hd D.safe
  let m := marks n (run (A,B))
  have hr : ∀ v ∉ removed D.U D.F, ∀ a ∈ kept m v, ∀ b ∈ kept m v, ¬ D.F.Adj a b := by
    intro v hv a ha b hb
    simp only [removed,mem_filter] at hv
    have hno : ¬Exception D.U D.F v :=
      fun he => hv ⟨mem_univ _,v,he,Or.inl rfl⟩
    exact (hfree v).resolve_left hno a (mem_kept.mp ha).1 b (mem_kept.mp hb).1
  refine ⟨⟨D.F,D.U,D.P,m,D.rings,D.host,D.separate,D.corner,hm,hr,?_⟩,rfl,rfl,rfl,rfl,?_⟩
  · intro S hS hP
    have hlo (i : Fin n) (hi : i ∈ S) : deg x i < 3 :=
      lt_of_not_ge fun hh => disjoint_left.mp hP hi (D.paid i (hs S hS i hi) hh)
    have used {i j : Fin n} (h : j ∈ kept m i) : D.U.Adj i j :=
      mem_neigh.mp (hm.subset _ (mem_kept.mp h).1)
    exact ⟨fun i hi j hj => hx.pair_safe (hlo i hi) (hlo j hj),
      fun i hi j hj k hk h1 h2 h3 => D.triangle i j k (used h1) (used h2) (used h3)
        (hlo i hi) (hlo j hj) (hlo k hk)⟩
  · rw [Cover.defect,Nat.cast_add]
    refine add_le_add le_rfl (le_trans ?_ (slot_bound_nat hm))
    apply Nat.cast_le.mpr
    have hc (i j) (h : D.F.Adj i j) : capacity D.F i = 1 ∧ (neigh D.U i).card ≤ 1 :=
      ⟨one_cap h,D.corner i j h⟩
    exact (Nat.add_le_add_right (charge_exceptions hm (two_cap _) hc) _).trans
      (le_of_eq (sum_add_sum_compl (removed D.U D.F)
        (fun i => capacity D.F i - (kept m i).card)))

theorem trimming :
    RunsInPolyTime EP ER run ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → Fin n → ℝ} (D : Prepared G x)
      {A B : Rows}, Feasible G x → Codes A D.U → Codes B D.F → Clean n B →
      ∃ C : Cover G, C.F = D.F ∧ C.U = D.U ∧ C.P = D.P ∧ C.m = marks n (run (A,B)) ∧
        (C.defect : ℝ) ≤ D.budget :=
  ⟨machine,by intro n G x D A B hx hu hf hb; exact as_cover D hx hu hf hb⟩

end Poly.Trim
