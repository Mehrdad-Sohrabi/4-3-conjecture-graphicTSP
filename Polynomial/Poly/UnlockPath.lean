import Poly.UnlockStrip
namespace Poly.Unlock
open Poly.Trim Poly.PrismCost Gap Gap.Slots Finset SimpleGraph Gap.Adaptive Gap.Shore Gap.Lines
variable {n k : ℕ} {s t i r x y p a : Fin n} {A : Rows} {G H : SimpleGraph (Fin n)}
theorem hop_here (h : Codes A G) (hxy : G.Adj x y)
    (hd : (neigh G x).card ≤ 2)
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
      (by rw [card_pair hne'];exact hd)
  rw [← eq,mem_insert,mem_singleton] at hu
  exact hu.resolve_left hv.2


variable {u : ℕ → Fin n}

lemma trace_arm (hc : Codes A H) (hs : Gap.Arm.Simple u k) (hf : u 0 = p) (he : u k = x)
    (ha : ∀ i < k, H.Adj (u i) (u (i+1)))
    (h₁ : (neigh H p).card ≤ 1) (h₂ : ∀ i, i+1 < k → (neigh H (u (i+1))).card ≤ 2) :
    (seek (A,p.val,x.val)).reverse = trail u k := by
  let r : Route := (A,p.val,x.val)
  have step (i) (hi : i < k) : onward r (trail u i) = trail u (i+1) := by
    have hne : u i ≠ x := by rw [← he];exact hs i k hi.le le_rfl hi
    cases i with
    | zero =>
      have hh := hop_here (r:=p) hc (ha 0 hi)
        (by rw [hf];omega) (.inl ⟨hf.symm ▸ h₁,hf.symm⟩)
      rw [hf] at hh hne
      simp only [onward,r,trail,List.headD_nil,Fin.val_inj,hne,ite_false,hh,hf]
    | succ i =>
      have hh := hop_here (r:=u i) hc (ha (i+1) hi) (h₂ _ hi)
        (.inr ⟨(ha i (by omega)).symm,hs i _ (by omega) (by omega) (by omega)⟩)
      simp only [onward,r,trail_next,List.headD_cons,Fin.val_inj,hne,ite_false,hh]
  have fixed : onward r (trail u k) = trail u k := by
    cases k with
    | zero => simp [onward,r,trail,← he,hf]
    | succ k => simp only [onward,r,trail_next,List.headD_cons,he,ite_true]
  have hk : k ≤ A.length := by
    rw [hc.1]
    have hi : Function.Injective (fun j : Fin (k+1) => u j.val) := by
      intro i j heq
      apply Fin.ext
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl|hl
      · exact hs _ _ (by omega) (by omega) hl heq
      exact hs _ _ (by omega) (by omega) hl heq.symm
    have := Fintype.card_le_of_injective _ hi
    simp at this
    omega
  have hi (i) (hi : i ≤ k) : (onward r)^[i] [] = trail u i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih (by omega),step i hi]
  rw [seek,List.reverse_reverse]
  change (onward r)^[A.length] [] = _
  rw [← Nat.sub_add_cancel hk,Function.iterate_add_apply,hi k le_rfl,Function.iterate_fixed fixed]

structure Shortcut (G : SimpleGraph (Fin n)) (p a x : Fin n) (u : ℕ → Fin n) (k : ℕ) : Prop where
  path : ArmPath (breakAt G p x) p a u k
  adj : G.Adj p x
  last : u k = x
  pa : G.Adj p a
  xa : x ≠ a
  pdeg : (neigh G p).card = 3

namespace Shortcut
variable (h : Shortcut G p a x u k)
include h

lemma px (i) (hi : i < k) : u i ≠ x := by
  rw [← h.last];exact h.path.simple _ _ hi.le le_rfl hi

lemma thin (i) (hi : i+1 < k) : (neigh G (u (i+1))).card = 2 := by
  have hh := Shore.away h.adj (h.path.away (by omega : i < k)) (h.px _ hi).symm
  rw [Shore.singleton,Shore.singleton] at hh
  exact hh.symm.trans (h.path.inner _ (by omega)).2

lemma locate (hc : Codes A G) :
    (seek (sub (A,p.val,p.val) (x.val,a.val),p.val,x.val)).reverse = trail u k := by
  let H := breakAt G p x
  have hep : H.Adj p a := ⟨h.pa,fun e => h.xa e.2.symm,fun e => h.adj.ne e.1⟩
  apply trace_arm (sub_codes hc p p x a) h.path.simple h.path.first h.last
  · intro i hi
    exact ⟨h.path.edge _ hi,fun e => (h.path.inner _ hi).1 e.2,fun e => h.path.away hi e.2⟩
  · have hd : d H {p} = 2 := Shore.ends h.adj (by rw [Shore.singleton,h.pdeg])
    have hh := break_eq hep {p}
    simp [h.pa.ne.symm,Shore.singleton] at hh
    rw [Shore.singleton] at hd
    change (neigh (breakAt H p a) p).card ≤ 1
    omega
  intro i hi
  exact le_trans (card_le_card (show neigh _ (u (i+1)) ⊆ neigh G (u (i+1)) from
    fun j hj => mem_neigh.mpr (mem_neigh.mp hj).1.1)) (h.thin _ hi).le

end Shortcut
end Poly.Unlock
