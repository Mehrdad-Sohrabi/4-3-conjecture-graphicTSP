import Gap.AdaptiveSmallCuts
import Gap.Arm

/-! # Every edge on a terminal arm is a sole exit towards that terminal -/
noncomputable section
namespace Gap.Adaptive
open Finset Labelled Terminal Source Slots Shore
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G H : SimpleGraph V}
    {p x : V} {r : ℕ → V} {k : ℕ} {A B : E → V} {f : V → ℕ} {R : E → Bool}

structure ArmPath (H : SimpleGraph V) (p x : V) (r : ℕ → V) (k : ℕ) : Prop where
  long : 3 ≤ k
  simple : Arm.Simple r k
  first : r 0 = p
  edge : ∀ i < k, H.Adj (r i) (r (i+1))
  inner : ∀ i < k, r (i+1) ≠ x ∧ (neigh H (r (i+1))).card = 2

namespace ArmPath
variable (h : ArmPath H p x r k) (plan : Source.Plan H x p A B f)
    (hle : ∀ v, (inc A B v).card ≤ (neigh H v).card)

include h in
omit [DecidableEq V] in
lemma away {i : ℕ} (hi : i < k) : r (i+1) ≠ p := by
  rw [← h.first]
  exact (h.simple 0 _ (by omega) (by omega) (by omega)).symm

include h plan hle in
lemma unique {i : ℕ} (hi : i < k) {e d : E} (he : A e = r (i+1))
    (hd : A d = r (i+1)) : e = d := by
  obtain ⟨g,hg⟩ := plan.up _ (h.inner i hi).1 (h.away hi)
  have hn : A g ≠ r (i+1) := fun hh => (plan.loopless g) (hh.trans hg.symm)
  have hs : ({e,d} : Finset E) ⊆ (inc A B (r (i+1))).erase g := by
    intro a ha
    have he' : A a = r (i+1) := by rw [mem_insert,mem_singleton] at ha; grind
    exact mem_erase.mpr ⟨fun hh => hn (hh ▸ he'),mem_filter.mpr ⟨mem_univ _,.inl he'⟩⟩
  have hl := card_le_card hs
  rw [card_erase_of_mem (show g ∈ inc A B (r (i+1)) from
    mem_filter.mpr ⟨mem_univ _,.inr hg⟩)] at hl
  have := (hle _).trans (h.inner i hi).2.le
  by_contra hx
  rw [card_pair hx] at hl
  omega

include h plan hle in
lemma labels (hf : Function.Injective f)
    (up : ∀ i j, H.Adj i j → f i < f j → ∃ e, B e = i ∧ A e = j) :
    ∀ i < k, ∃ e, A e = r (i+1) ∧ B e = r i := by
  have drop (i) (hi : i < k) : f (r i) < f (r (i+1)) := by
    induction i with
    | zero =>
      obtain ⟨v,_,hv⟩ := exists_min_image univ f ⟨p,mem_univ _⟩
      have hv' : v = p := by
        by_contra h'
        obtain ⟨d,hd⟩ := plan.down v h'
        exact (plan.desc d).not_ge (hd.symm ▸ hv _ (mem_univ _))
      rw [← h.first] at hv'
      exact lt_of_le_of_ne (hv' ▸ hv _ (mem_univ _)) (hf.ne (h.edge 0 hi).ne)
    | succ i ih =>
      rcases lt_or_gt_of_ne (hf.ne (h.edge (i+1) hi).ne) with hl|hl
      · exact hl
      obtain ⟨e,he,ha⟩ := up _ _ (h.edge i (by omega)) (ih (by omega))
      obtain ⟨d,hd,hb⟩ := up _ _ (h.edge (i+1) hi).symm hl
      obtain rfl := unique h plan hle (by omega) ha hb
      exact (h.simple _ _ (by omega) (by omega) (by omega) (he.symm.trans hd)).elim
  intro i hi
  obtain ⟨e,he,ha⟩ := up _ _ (h.edge i hi) (drop i hi)
  exact ⟨e,ha,he⟩

include h hle in
lemma bound {i : ℕ} (hi : i < k) :
    (inc (aug A p) (aug B x) (r (i+1))).card ≤ 2 := by
  rw [card_inc,ite_eq_right (not_or.mpr ⟨(h.inner _ hi).1,h.away hi⟩),zero_add]
  exact (hle _).trans (h.inner _ hi).2.le

include h plan hle in
lemma reserved (hcov : ∀ v, v ≠ p → Covered (aug A p) (aug B x) (aug R false) v)
    {i : ℕ} (hi : i < k) {e : E} (he : A e = r (i+1)) : R e = true := by
  rcases hcov _ (h.away hi) with ⟨(_|d),hd,hr⟩|⟨hh,_⟩
  · exact Bool.false_ne_true hr |>.elim
  · have hd' : A d = r (i+1) := (mem_filter.mp hd).2
    obtain rfl := unique h plan hle hi he hd'
    exact hr
  have := bound h hle hi
  omega

include h hle in
lemma missing (C : Option E → Bool)
    (hC : ∀ v, Even ((inc (aug A p) (aug B x) v).filter (fun e => C e)).card)
    {i : ℕ} (hi : i < k) {e d : E} (he : A e = r (i+1)) (hd : B d = r (i+1))
    (ho : C (some e) = false) : C (some d) = false := by
  by_contra! hn
  let S := inc (aug A p) (aug B x) (r (i+1))
  let T := S.filter (fun e => C e)
  have hp : 0 < T.card := card_pos.mpr ⟨some d,
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inr hd⟩,by simpa using hn⟩⟩
  have hu : T ⊆ S.erase (some e) := by
    intro g hg
    exact mem_erase.mpr ⟨fun he => by have := (mem_filter.mp hg).2; grind,(mem_filter.mp hg).1⟩
  have hs := card_le_card hu
  rw [card_erase_of_mem (show some e ∈ S from mem_filter.mpr ⟨mem_univ _,.inl he⟩)] at hs
  have hz : S.card ≤ 2 := bound h hle hi
  have ht : Even T.card := hC _
  rw [Nat.even_iff] at ht
  omega

end ArmPath
end Gap.Adaptive
