import Poly.TrimSigns

namespace Poly.Trim
open Gap Gap.Slots Finset
variable {n : ℕ} {F : SimpleGraph (Fin n)} {A : Rows} {H : List ℕ}
    {x d : Fin n → Fin n → ℝ} {w : Fin n}

def Starts (F : SimpleGraph (Fin n)) (x : Fin n → Fin n → ℝ) (H : List ℕ) : Prop :=
  (∀ k ∈ H, k < n) ∧ ∀ i : Fin n, i.val ∈ H ↔ 3 ≤ deg x i ∧ (neigh F i).Nonempty

noncomputable def adjust (n : ℕ) (A : Rows) (H : List ℕ) (i j : Fin n) : ℝ :=
  bump A H i.val j.val

theorem sign_value (ha : Codes A F) (hc : Gap.Ring.Cycles F)
    (hd : Gap.Ring.Elimination F w d) {i j : Fin n} {b : Bool}
    (h : tag i.val j.val b ∈ spread A w.val) : d i j = amount b := by
  obtain ⟨u,v,r,he,hr⟩ := sign_sound ha hc hd h
  simp only [tag,Prod.mk.injEq,← Fin.ext_iff] at he
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
  exact hr

theorem reaches (ha : Codes A F) (hc : Gap.Ring.Cycles F) (hr : Rigid F)
    (hw : (neigh F w).Nonempty) (i : Fin n) :
    (spread A w.val).any (fun p => p.1.1 == i.val) ↔ F.Reachable w i := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a,ha',he⟩
    obtain ⟨d,hd⟩ := Gap.Ring.exists_elimination hc hr hw
    obtain ⟨u,v,r,rfl,hv⟩ := sign_sound ha hc hd ha'
    have hne : d u v ≠ 0 := by rw [hv]; cases r <;> norm_num [amount]
    have hui : u = i := Fin.ext (beq_iff_eq.mp he)
    exact hui ▸ ((hd.support_iff hr u v).mp hne).2
  intro h
  have hi : (neigh F i).Nonempty := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    cases h with
    | refl => exact hw
    | tail _ he => exact ⟨_,mem_neigh.mpr he.symm⟩
  obtain ⟨j,hj⟩ := hi
  obtain ⟨b,hb⟩ := sign_complete ha hw (mem_neigh.mp hj) h
  exact ⟨_,hb,by simp [tag]⟩

theorem pool_eq (ha : Codes A F) (hc : Gap.Ring.Cycles F) (hr : Rigid F)
    (hs : Starts F x H) {i j : Fin n} (h : F.Reachable i j) :
    pool A H i.val = pool A H j.val := by
  unfold pool
  apply List.filter_congr
  intro k hk
  let u : Fin n := ⟨k,hs.1 _ hk⟩
  have hu := ((hs.2 u).mp hk).2
  apply Bool.eq_iff_iff.mpr
  exact (reaches ha hc hr hu i).trans
    ((show F.Reachable u i ↔ F.Reachable u j from
      ⟨fun a => a.trans h,fun a => a.trans h.symm⟩).trans (reaches ha hc hr hu j).symm)

theorem root_choice (ha : Codes A F) (hc : Gap.Ring.Cycles F) (hr : Rigid F)
    (hs : Starts F x H) {i : Fin n} {k : ℕ} (hk : k ∈ pool A H i.val) :
    ∃ w : Fin n, k = w.val ∧ F.Reachable w i ∧ 3 ≤ deg x w ∧ (neigh F w).Nonempty := by
  obtain ⟨h,he⟩ := List.mem_filter.mp hk
  let w : Fin n := ⟨k,hs.1 _ h⟩
  have hh := (hs.2 w).mp h
  exact ⟨w,rfl,(reaches ha hc hr hh.2 i).mp he,hh⟩

theorem adjust_eq (ha : Codes A F) (hc : Gap.Ring.Cycles F) (hw : (neigh F w).Nonempty)
    (hd : Gap.Ring.Elimination F w d) {i : Fin n} (h : F.Reachable w i)
    {l : List ℕ} (hl : pool A H i.val = w.val :: l) (j : Fin n) :
    adjust n A H i j = d i j := by
  by_cases hij : F.Adj i j
  · obtain ⟨b,hb⟩ := sign_complete ha hw hij h
    by_cases ht : tag i.val j.val true ∈ spread A w.val
    · rw [sign_value ha hc hd ht]
      norm_num [adjust,bump,hl,ha.2,hij,ht,amount]
    cases b
    · rw [sign_value ha hc hd hb]
      norm_num [adjust,bump,hl,ha.2,hij,ht,amount]
    exact (ht hb).elim
  simp [adjust,bump,hd.supp _ _ hij,ha.2,hij]

theorem change_spec (ha : Codes A F) (hc : Gap.Ring.Cycles F) (hr : Rigid F)
    (hs : Starts F x H) : Change x F (adjust n A H) := by
  have none (i : Fin n) (hp : pool A H i.val = []) (j : Fin n) :
      adjust n A H i j = 0 := by simp [adjust,bump,hp]
  have zero (i j : Fin n) (h : ¬ F.Adj i j) : adjust n A H i j = 0 := by
    simp [adjust,bump,ha.2,h]
  refine ⟨?_,zero,?_,?_,?_⟩
  · intro i j
    by_cases hij : F.Adj i j
    · have h := pool_eq ha hc hr hs hij.reachable
      cases hp : pool A H i.val with
      | nil => rw [none i hp,none j (h.symm.trans hp)]
      | cons k ks =>
        obtain ⟨w,rfl,hw,_,hne⟩ := root_choice ha hc hr hs (show k ∈ pool A H i.val by simp [hp])
        obtain ⟨d,hd⟩ := Gap.Ring.exists_elimination hc hr hne
        rw [adjust_eq ha hc hne hd hw hp,adjust_eq ha hc hne hd
          (hw.trans hij.reachable) (h.symm.trans hp),hd.symm]
    rw [zero _ _ hij,zero _ _ (fun h => hij h.symm)]
  · intro i j
    cases hp : pool A H i.val with
    | nil => exact Or.inl (none i hp j)
    | cons k ks =>
      obtain ⟨w,rfl,hw,_,hne⟩ := root_choice ha hc hr hs (show k ∈ pool A H i.val by simp [hp])
      obtain ⟨d,hd⟩ := Gap.Ring.exists_elimination hc hr hne
      rw [adjust_eq ha hc hne hd hw hp]
      exact hd.entries i j
  · intro i
    cases hp : pool A H i.val with
    | nil => left; simp [deg,none i hp]
    | cons k ks =>
      obtain ⟨w,rfl,hw,hhi,hne⟩ := root_choice ha hc hr hs (show k ∈ pool A H i.val by simp [hp])
      obtain ⟨d,hd⟩ := Gap.Ring.exists_elimination hc hr hne
      have he : deg (adjust n A H) i = deg d i :=
        sum_congr rfl fun j _ => adjust_eq ha hc hne hd hw hp j
      rw [he]
      by_cases h : i = w
      · subst i; exact Or.inr ⟨hd.root,hhi,hne⟩
      exact Or.inl (hd.others i h)
  intro i j hij
  cases hp : pool A H i.val with
  | nil =>
    refine ⟨fun _ w hw => ?_,fun _ => none i hp j⟩
    by_contra! hhi
    have hw' : (neigh F w).Nonempty := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at hw
      cases hw with
      | refl => exact ⟨_,mem_neigh.mpr hij⟩
      | tail _ he => exact ⟨_,mem_neigh.mpr he.symm⟩
    have hm : w.val ∈ pool A H i.val :=
      List.mem_filter.mpr ⟨(hs.2 w).mpr ⟨hhi,hw'⟩,(reaches ha hc hr hw' i).mpr hw.symm⟩
    simp [hp] at hm
  | cons k ks =>
    obtain ⟨w,rfl,hw,hhi,hne⟩ := root_choice ha hc hr hs (show k ∈ pool A H i.val by simp [hp])
    obtain ⟨d,hd⟩ := Gap.Ring.exists_elimination hc hr hne
    rw [adjust_eq ha hc hne hd hw hp]
    exact ⟨fun he => ((hd.support_iff hr i j).mpr ⟨hij,hw⟩ he).elim,
      fun h => ((h w hw.symm).not_ge hhi).elim⟩

end Poly.Trim
