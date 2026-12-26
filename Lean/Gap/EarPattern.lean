import Gap.EarPortSet

/-! # Simultaneous gates at three active sites

The flags are the odd parities on the two internal incidences of
a site. With at most three active sites either all are even or two
are odd. We retain the all-even outcome, including at probability zero.
-/
noncomputable section
namespace Gap.Ear
open Finset Labelled Missing Accounts Contraction Assembly
open scoped Classical

lemma ordered_triple {n : ℕ} {S : Finset (Fin n)} (h : S.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ S = {a,b,c} := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp h
  rcases lt_or_gt_of_ne hab with h|h
  · rcases lt_or_gt_of_ne hbc with h'|h'
    · exact ⟨_,_,_,h,h',rfl⟩
    rcases lt_or_gt_of_ne hac with h''|h''
    · exact ⟨_,_,_,h'',h',by ext; simp;tauto⟩
    exact ⟨_,_,_,h'',h,by ext; simp;tauto⟩
  rcases lt_or_gt_of_ne hac with h'|h'
  · exact ⟨_,_,_,h,h',by ext; simp;tauto⟩
  rcases lt_or_gt_of_ne hbc with h''|h''
  · exact ⟨_,_,_,h'',h',by ext; simp;tauto⟩
  exact ⟨_,_,_,h'',h,by ext; simp;tauto⟩

lemma tri_even {V : Type} [Fintype V] [DecidableEq V] (f : V → ℕ) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : Even (∑ i, f i)) (h : ∀ i, i ≠ a → i ≠ b → i ≠ c → Even (f i)) :
    Even (f a + (f b + f c)) := by
  have hr : Even (∑ i ∈ ({a,b,c} : Finset V)ᶜ, f i) := by
    apply even_sum
    intro i hi
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hi
    exact h _ hi.1 hi.2.1 hi.2.2
  rw [← sum_add_sum_compl ({a,b,c} : Finset V),Nat.even_add] at he
  simpa [hab,hac,hbc] using he.mpr hr

namespace Wiring
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  (X : Wiring M G) {k : Member M} (W : Wheel G k)

def requestAt (k : Member M) (v : V) : Finset X.Wire :=
  if X.Active k v then X.insideAt k v else ∅

lemma bundle (k : Member M) : Bundle (X.requestAt k) X.a X.b := by
  intro v hv
  by_cases hh : X.Active k v
  · simp only [requestAt,ite_eq_left hh]
    exact ⟨filter_subset _ _,hh⟩
  simp [requestAt,hh] at hv

def mark (B : X.Wire → Bool) (x : Fin (fiber k).card) :=
  flag (X.insideAt k (W.point x)) B

lemma mark_true (B : X.Wire → Bool) (x) : X.mark W B x = true ↔
    Odd (marks X.a X.b (fiber k) B (W.point x)) := by
  simp only [mark,flag,marks,insideAt,decide_eq_true_eq]

lemma mark_law {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}
    (h : Equipped (X.requestAt k) (fiber k) p B) {x} (hx : x ∈ X.activeSet W) :
    Circle.Marginal p (fun i => X.mark W (B i) x) (2/3) := by
  have he := (X.active_mem _ _).mp hx
  have hg := h.2 _ (W.atPos x).property
  change (X.requestAt k (W.point x)).Nonempty → _ at hg
  unfold requestAt at hg
  simp only [ite_eq_left he] at hg
  apply hg
  obtain ⟨e,_,_,_,hh,_⟩ := he
  exact ⟨_,of_decide_eq_true hh⟩

lemma quiet (B : X.Wire → Bool) (hb : ∀ v, Even ((inc X.a X.b v).filter fun e => B e).card)
    (v : V) (hv : v ∈ fiber k → ¬X.Active k v) : Even (marks X.a X.b (fiber k) B v) := by
  by_cases h : v ∈ fiber k
  · exact no_split_even (fun e => (X.physical e).ne) hb (filter_subset _ _) (hv h)
  have he : X.insideAt k v = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro e he
    simp only [insideAt,Missing.inner,inc,mem_filter] at he
    grind
  change Even ((X.insideAt k v).filter _).card
  simp [he]

variable {a b c : Fin (fiber k).card}
lemma odd_pattern (B : X.Wire → Bool) (hb : ∀ v, Even ((inc X.a X.b v).filter fun e => B e).card)
    (hs : X.activeSet W = {a,b,c}) (x : Fin (fiber k).card) :
    Odd (marks X.a X.b (fiber k) B (W.point x)) ↔
      (x = a ∧ X.mark W B a) ∨ (x = b ∧ X.mark W B b) ∨ (x = c ∧ X.mark W B c) := by
  simp_rw [X.mark_true]
  by_cases h : x ∈ X.activeSet W
  · rw [hs,mem_insert,mem_insert,mem_singleton] at h
    grind
  have hx : Even (marks X.a X.b (fiber k) B (W.point x)) :=
    X.quiet B hb _ (fun _ ha => h ((X.active_mem _ _).mpr ha))
  rw [hs,mem_insert,mem_insert,mem_singleton] at h
  rw [← Nat.not_even_iff_odd]
  tauto

lemma trichotomy (B : X.Wire → Bool) (hb : ∀ v, Even ((inc X.a X.b v).filter fun e => B e).card)
    (hs : X.activeSet W = {a,b,c}) (hab : a < b) (hbc : b < c) :
    Circle.Saturated (X.mark W B a) (X.mark W B b) (X.mark W B c) ∨
    (X.mark W B a = false ∧ X.mark W B b = false ∧ X.mark W B c = false) := by
  have hinj : Function.Injective W.point := fun _ _ h => W.atPos.injective (Subtype.ext h)
  have he : Even (marks X.a X.b (fiber k) B (W.point a) +
      (marks X.a X.b (fiber k) B (W.point b) + marks X.a X.b (fiber k) B (W.point c))) := by
    apply tri_even _ (hinj.ne hab.ne) (hinj.ne (hab.trans hbc).ne) (hinj.ne hbc.ne)
      (even_total (fun e => (X.physical e).ne))
    intro v hva hvb hvc
    apply X.quiet _ hb
    intro hv h
    obtain ⟨i,hi,rfl⟩ := X.physical_site W hv h
    rw [hs,mem_insert,mem_insert,mem_singleton] at hi
    grind
  rw [Nat.even_add,Nat.even_add] at he
  have hh (x) := X.mark_true W B x
  simp only [← Nat.not_even_iff_odd] at hh
  unfold Circle.Saturated
  cases ha : X.mark W B a <;> cases hb' : X.mark W B b <;> cases hc : X.mark W B c <;>
    first | decide | (have := hh a;have := hh b;have := hh c;grind)

end Wiring
end Gap.Ear
