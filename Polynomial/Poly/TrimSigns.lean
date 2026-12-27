import Poly.TrimFlood
import Gap.High

namespace Poly.Trim
open Gap Gap.Slots Finset

variable {n : ℕ} {F : SimpleGraph (Fin n)} {A : Rows} {w : Fin n}
    {d : Fin n → Fin n → ℝ}

noncomputable def amount (b : Bool) : ℝ := if b then 1/2 else -(1/2)

theorem flip_sign (hc : Gap.Ring.Cycles F) (hd : Gap.Ring.Elimination F w d)
    {i j k : Fin n} (hi : i ≠ w) (hj : F.Adj i j) (hk : F.Adj i k) (hne : j ≠ k) :
    d i k = -d i j := by
  have he : ({j,k} : Finset (Fin n)) = neigh F i := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_neigh.mpr hj) (singleton_subset_iff.mpr (mem_neigh.mpr hk))
    rw [card_pair hne]
    rcases hc i with h|h <;> omega
  have hr : deg d i = ∑ a ∈ neigh F i, d i a :=
    (sum_subset (subset_univ _) fun a _ h => hd.supp i a (mt mem_neigh.mpr h)).symm
  rw [hd.others i hi,← he,sum_pair hne] at hr
  linarith

theorem space_iff (a : Arc) :
    a ∈ space n ↔ ∃ i j : Fin n, ∃ b : Bool, a = tag i.val j.val b := by
  simp only [space,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨i,hi,j,hj,he|he⟩
    · exact ⟨⟨i,hi⟩,⟨j,hj⟩,false,he⟩
    exact ⟨⟨i,hi⟩,⟨j,hj⟩,true,he⟩
  rintro ⟨i,j,b,rfl⟩
  exact ⟨i.val,i.isLt,j.val,j.isLt,by cases b <;> simp⟩

theorem sign_sound (ha : Codes A F) (hc : Gap.Ring.Cycles F)
    (hd : Gap.Ring.Elimination F w d) {a : Arc} (h : a ∈ spread A w.val) :
    ∃ i j : Fin n, ∃ b, a = tag i.val j.val b ∧ d i j = amount b := by
  unfold spread at h
  rw [ha.1] at h
  refine close_sound (fun a => ∃ i j : Fin n, ∃ b, a = tag i.val j.val b ∧
    d i j = amount b) ?_ ?_ a h
  · intro a hm hs
    obtain ⟨i,j,b,rfl⟩ := (space_iff a).mp hm
    simp [seed,tag,← Fin.ext_iff,ha.2] at hs
    obtain ⟨⟨rfl,hij⟩,rfl⟩ := hs
    exact ⟨_,_,false,rfl,hd.drop _ hij⟩
  intro a hm b hb hmove
  obtain ⟨i,j,u,rfl⟩ := (space_iff a).mp hm
  obtain ⟨k,l,v,rfl,hdv⟩ := hb
  refine ⟨i,j,u,rfl,?_⟩
  simp [move,tag,← Fin.ext_iff,ha.2] at hmove
  rcases hmove with ⟨⟨rfl,rfl⟩,rfl⟩|⟨⟨⟨⟨rfl,hi⟩,hne⟩,hij⟩,hvu⟩
  · exact (hd.symm _ _).trans hdv
  have hkl : F.Adj k l := by
    by_contra hno
    rw [hd.supp _ _ hno] at hdv
    cases v <;> norm_num [amount] at hdv
  rw [flip_sign hc hd hi hkl hij hne,hdv]
  cases v <;> cases u <;> simp_all [amount]

theorem sign_complete (ha : Codes A F) (_hw : (neigh F w).Nonempty)
    {i j : Fin n} (hij : F.Adj i j) (hr : F.Reachable w i) :
    ∃ b, tag i.val j.val b ∈ spread A w.val := by
  let R (i j : Fin n) (b : Bool) := tag i.val j.val b ∈ spread A w.val
  have grow (i j : Fin n) (b : Bool) (h : seed (A,w.val) (tag i.val j.val b) ∨
      ∃ k l : Fin n, ∃ v, R k l v ∧ move (A,w.val) (tag k.val l.val v) (tag i.val j.val b)) :
      R i j b := by
    apply close_closed
    · change tag _ _ _ ∈ space A.length
      rw [ha.1]
      exact (space_iff _).mpr ⟨_,_,b,rfl⟩
    rcases h with h|⟨k,l,v,h,h'⟩
    · exact Or.inl h
    exact Or.inr ⟨_,h,h'⟩
  have root (k : Fin n) (hk : F.Adj w k) : R w k false :=
    grow _ _ _ (Or.inl (by simp [seed,tag,ha.2,hk]))
  have reverse (i j : Fin n) (u : Bool) (h : R i j u) : R j i u :=
    grow _ _ _ (Or.inr ⟨i,j,u,h,by simp [move,tag]⟩)
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr generalizing j with
  | refl => exact ⟨false,root j hij⟩
  | @tail k i _ hki ih =>
    by_cases hi : i = w
    · subst i; exact ⟨false,root j hij⟩
    obtain ⟨b,hb⟩ := ih hki
    have h := reverse _ _ b hb
    by_cases hne : k = j
    · subst j; exact ⟨b,h⟩
    exact ⟨!b,grow _ _ _ (Or.inr ⟨i,k,b,h,by
      simp [move,tag,ha.2,← Fin.ext_iff,hi,hij,hne]⟩)⟩

end Poly.Trim
