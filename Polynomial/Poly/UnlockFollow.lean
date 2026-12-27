import Poly.UnlockWalk

namespace Poly.Unlock
open Poly.Trim Poly.PrismCost Gap Gap.Slots Finset SimpleGraph
variable {n k : ℕ} {s t i r x y : Fin n} {A : Rows} {G : SimpleGraph (Fin n)}

def tag (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

theorem hop (h : Codes A G) (hxy : G.Adj x y)
    (hd : ∀ v, (neigh G v).card ≤ 2)
    (hp : ((neigh G x).card ≤ 1 ∧ r = x) ∨ (G.Adj x r ∧ r ≠ y)) :
    (((List.range A.length).filter fun j =>
      (row A x.val).contains j && j != r.val).headD 0) = y.val := by
  let D := (List.range A.length).filter fun j =>
    (row A x.val).contains j && j != r.val
  have hne : y ≠ r := by have := hxy.ne; grind
  have hy : y.val ∈ D := by
    simp [D,h.1,h.2,Fin.val_inj,hne,hxy]
  have ha : D.headD 0 ∈ D := by
    have hx : D ≠ [] := List.ne_nil_of_mem hy
    cases hD : D with
    | nil => contradiction
    | cons => exact List.mem_cons_self
  obtain ⟨hl,hh⟩ := List.mem_filter.mp ha
  rw [h.1] at hl
  let u : Fin n := ⟨D.headD 0,List.mem_range.mp hl⟩
  have hv : G.Adj x u ∧ u ≠ r := by
    change ((row A x.val).contains u.val && u.val != r.val) = true at hh
    simpa [h.2,Fin.val_inj] using hh
  suffices hu : u = y from congrArg Fin.val hu
  have hu : u ∈ neigh G x := mem_neigh.mpr hv.1
  have hy' : y ∈ neigh G x := mem_neigh.mpr hxy
  rcases hp with ⟨hp,_⟩|⟨he,hne'⟩
  · exact card_le_one.mp hp _ hu _ hy'
  have eq : ({r,y} : Finset (Fin n)) = neigh G x :=
    eq_of_subset_of_card_le (insert_subset (mem_neigh.mpr he) (singleton_subset_iff.mpr hy'))
      (by rw [card_pair hne'];exact hd _)
  rw [← eq,mem_insert,mem_singleton] at hu
  exact hu.resolve_left hv.2

theorem follow (h : Codes A G) (hd : ∀ v, (neigh G v).card ≤ 2)
    (P : G.Walk i t) (hs : P.support.Nodup)
    (hp : ((neigh G i).card ≤ 1 ∧ r = i) ∨ (G.Adj i r ∧ r ∉ P.support))
    (hk : P.length ≤ k) (w : List Edge) (hw : w.headD (s.val,s.val) = (r.val,i.val)) :
    (onward (A,s.val,t.val))^[k] w = (trace (tag n) P).reverse ++ w := by
  induction P generalizing r w k with
  | @nil i =>
    have hx : onward (A,s.val,i.val) w = w := by simp only [onward,hw,ite_true]
    rw [Function.iterate_fixed hx]
    rfl
  | @cons i j t he P ih =>
    have hh := List.nodup_cons.mp hs
    have hne : i ≠ t := fun e => hh.1 (e.symm ▸ P.end_mem_support)
    have hx := hop (r:=r) h he hd (hp.imp_right fun a =>
      ⟨a.1,fun eq => a.2 (eq.symm ▸ List.mem_cons_of_mem _ P.start_mem_support)⟩)
    have ht : onward (A,s.val,t.val) w = (i.val,j.val) :: w := by
      simp only [onward,hw,Fin.val_inj,hne,ite_false,hx]
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply,ht,ih hh.2 (.inr ⟨he.symm,hh.1⟩)
        (by simpa using hk) _ rfl]
      simp [trace,tag]

theorem found_arm (h : Codes A G) (hd : ∀ v, (neigh G v).card ≤ 2)
    (hi : (neigh G i).card ≤ 1) (P : G.Walk i t) (hs : P.support.Nodup) :
    arm (A,i.val,t.val) = packArm (tag n) P := by
  have hk : P.length ≤ A.length := by
    have hh := card_le_univ P.support.toFinset
    rw [List.toFinset_card_of_nodup hs,P.length_support,Fintype.card_fin] at hh
    rw [h.1];omega
  have H := follow (s:=i) h hd P hs (.inl ⟨hi,rfl⟩) hk [] rfl
  simp [arm,packArm,seek,H,tag]

end Poly.Unlock
