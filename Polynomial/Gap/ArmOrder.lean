import Gap.Arm

/-! # A degree-two arm towards the sink in a bipolar orientation -/
noncomputable section
namespace Gap.Arm
open Finset Labelled Terminal Slots
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {H : SimpleGraph V}
  {s t : V} {r : ℕ → V} {k : ℕ} {a b : E → V} {f : V → ℕ} {R : E → Bool}

/-- Arm starts at the sink. Every other vertex, including the far end,
is a nonterminal of degree at most two in the reduced graph. -/
structure Chain (H : SimpleGraph V) (s t : V) (r : ℕ → V) (k : ℕ) : Prop where
  root : r 0 = t
  simple : Simple r k
  edge : ∀ i, i < k → H.Adj (r i) (r (i+1))
  thin : ∀ i, i < k → r (i+1) ≠ s ∧ (neigh H (r (i+1))).card ≤ 2

structure Order (H : SimpleGraph V) (s t : V) (a b : E → V) (f : V → ℕ) (R : E → Bool) : Prop where
  adj : ∀ e, H.Adj (a e) (b e)
  drop : ∀ e, f (b e) < f (a e)
  deg : ∀ v, (inc a b v).card ≤ (neigh H v).card
  down : ∀ v, v ≠ t → ∃ e, a e = v
  up : ∀ v, v ≠ s → v ≠ t → ∃ e, b e = v
  covered : ∀ v, v ≠ t → Covered (aug a t) (aug b s) (aug R false) v

variable (P : Chain H s t r k) (O : Order H s t a b f R)
include P O

theorem along (i : ℕ) (hi : i < k) : f (r i) < f (r (i+1)) := by
  induction i with
  | zero =>
    obtain ⟨v,hv,hm⟩ := exists_min_image univ f ⟨t,mem_univ _⟩
    have hv' : v = t := by
      by_contra h
      obtain ⟨e,rfl⟩ := O.down _ h
      exact (O.drop _).not_ge (hm _ (mem_univ _))
    obtain ⟨e,he⟩ := O.down (r 1) (by rw [← P.root];exact (P.simple 0 1 (by omega) hi (by omega)).symm)
    rw [P.root,← hv',← he]
    exact lt_of_le_of_lt (hm _ (mem_univ _)) (O.drop _)
  | succ i ih =>
    have hl := ih (by omega)
    obtain ⟨hs,hc⟩ := P.thin i (by omega)
    obtain ⟨d,hd⟩ := O.up _ hs (by rw [← P.root]; exact (P.simple 0 (i+1) (by omega) (by omega) (by omega)).symm)
    have ha := O.adj d
    have hu := O.drop d
    rw [hd] at ha hu
    have he := mem_neigh.mpr (P.edge i (by omega)).symm
    have heq : a d = r (i+1+1) := by
      apply (card_le_one (s := (neigh H (r (i+1))).erase (r i))).mp
        (by rw [card_erase_of_mem he];omega)
      · exact mem_erase.mpr ⟨by intro h;rw [h] at hu;omega,mem_neigh.mpr ha.symm⟩
      exact mem_erase.mpr ⟨(P.simple i (i+1+1) (by omega) hi (by omega)).symm,mem_neigh.mpr (P.edge _ hi)⟩
    rwa [← heq]

theorem reserved (i : ℕ) (hi : i < k) :
    ∃ e, a e = r (i+1) ∧ b e = r i ∧ R e = true := by
  have hl := along P O i hi
  obtain ⟨hs,hc⟩ := P.thin i hi
  have ht : r (i+1) ≠ t := by rw [← P.root];exact (P.simple 0 (i+1) (by omega) hi (by omega)).symm
  obtain ⟨d,hd⟩ := O.up _ hs ht
  have ha := O.adj d
  have hu := O.drop d
  rw [hd] at ha hu
  have he := mem_neigh.mpr ha.symm
  rcases O.covered _ ht with ⟨e,he',hr⟩|⟨h3,_⟩
  · have hex := (mem_filter.mp he').2
    cases e with
    | none => exact (ht hex.symm).elim
    | some e =>
      change a e = r (i+1) at hex
      refine ⟨e,hex,?_,hr⟩
      have hd' := O.drop e
      have ha' := O.adj e
      rw [hex] at hd' ha'
      apply (card_le_one (s := (neigh H (r (i+1))).erase (a d))).mp
        (by rw [card_erase_of_mem he];omega)
      · exact mem_erase.mpr ⟨by intro h;rw [h] at hd';omega,mem_neigh.mpr ha'⟩
      exact mem_erase.mpr ⟨by intro h;rw [h] at hl;omega,mem_neigh.mpr (P.edge i hi).symm⟩
  · rw [card_inc,ite_eq_right (not_or.mpr ⟨hs,ht⟩),zero_add] at h3
    have := O.deg (r (i+1))
    omega

theorem arm_edges (hk : 0 < k) :
    ∃ e : ℕ → E, ∀ i, i < k → a (e i) = r (i+1) ∧ b (e i) = r i ∧ R (e i) = true := by
  obtain ⟨d,_⟩ := reserved P O 0 hk
  exact ⟨fun i => if hi : i < k then (reserved P O i hi).choose else d,fun i hi => by
    simp only [dite_eq_left hi]
    exact (reserved P O i hi).choose_spec⟩

theorem doubled (e : ℕ → E) (he : ∀ i, i < k → a (e i) = r (i+1) ∧
    b (e i) = r i ∧ R (e i) = true)
    (C : Option E → Bool)
    (hC : ∀ v, Even ((inc (aug a t) (aug b s) v).filter (fun d => C d)).card)
    (h0 : C (some (e 0)) = false) :
    ∀ i, i < k → 2 ≤ matrix a b (copies R (fun d => C (some d))) (r i) (r (i+1)) := by
  have bit (i : ℕ) (hi : i < k) : C (some (e i)) = false := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      specialize ih (by omega)
      obtain ⟨hs,hc⟩ := P.thin i (by omega)
      have ht : r (i+1) ≠ t := by rw [← P.root];
                                   exact (P.simple 0 (i+1) (by omega) (by omega) (by omega)).symm
      have hneq : e i ≠ e (i+1) := by
        intro h
        have ha := (he i (by omega)).1
        rw [h,(he _ hi).1] at ha
        exact P.simple (i+1) (i+1+1) (by omega) hi (by omega) ha.symm
      have heq : inc a b (r (i+1)) = {e i,e (i+1)} := by
        symm
        apply eq_of_subset_of_card_le
        · intro u hu
          simp only [mem_insert,mem_singleton] at hu
          rcases hu with rfl|rfl
          · exact mem_filter.mpr ⟨mem_univ _,Or.inl (he i (by omega)).1⟩
          exact mem_filter.mpr ⟨mem_univ _,Or.inr (he _ hi).2.1⟩
        simpa [hneq] using (O.deg _).trans hc
      have h := hC (r (i+1))
      rw [card_chosen,ite_eq_right (by simp [hs,ht]),zero_add,heq] at h
      cases hv : C (some (e (i+1)))
      · rfl
      · simp only [filter_insert,filter_singleton,ih,hv] at h; simp at h
  intro i hi
  obtain ⟨ha,hb,hr⟩ := he i hi
  unfold matrix
  apply le_trans _ (single_le_sum (f := fun d =>
    (if r (i+1) = b d then if r i = a d then copies R (fun z => C (some z)) d else 0 else 0) +
    (if r (i+1) = a d then if r i = b d then copies R (fun z => C (some z)) d else 0 else 0))
    (fun _ _ => Nat.zero_le _) (mem_univ (e i)))
  simp [copies,ha,hb,hr,bit i hi]

end Gap.Arm
