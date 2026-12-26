import Gap.Accounts

/-! # Simultaneous arbitrary gates and cubic pair requests -/
namespace Gap.Missing
open Finset Labelled Circle.Stem
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (P : V → Finset E) (a b : E → V)
def flag (T : Finset E) (B : E → Bool) := decide (Odd (T.filter fun e => B e).card)

lemma flag_eq (h : Bundle P a b) (C : Label P → Bool) (hc : Valid P a b C)
    (v : V) (hv : (P v).Nonempty) :
    flag (P v) (fun e => C (.inl e)) = C (.inr ⟨v,hv⟩) := by
  let w : Site P := ⟨v,hv⟩
  have hcub : inc (tail P a) (head P b) (v,true) =
      insert (.inr w) ((P v).image Sum.inl) := by
    ext d
    cases d with
    | inl e =>
      have hin : e ∈ P v → a e = v ∨ b e = v := fun he => (mem_filter.mp ((h v hv).1 he)).2
      simp [inc,tail,head,pin]
      grind
    | inr u =>
      rw [inc,mem_filter]
      simp [tail,head,w,Subtype.ext_iff]
  have he := (hc (v,true)).1
  rw [hcub,card_filter,sum_insert (by simp),sum_image Sum.inl_injective.injOn,
    ← card_filter,Nat.even_add] at he
  unfold flag
  apply Bool.eq_iff_iff.mpr
  change _ ↔ C (.inr w) = true
  rw [decide_eq_true_eq,← Nat.not_even_iff_odd,← he]
  cases C (.inr w) <;> decide

theorem bundles (hl : ∀ e, a e ≠ b e) (h : Bundle P a b) (hb : noBridge a b) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → E → Bool),
      Accounts.Law a b p B ∧
      (∀ i v, (P v).card = 2 → ∃ e ∈ P v, B i e = true) ∧
      ∀ v, (P v).Nonempty → (∑ i, if flag (P v) (B i) then p i else 0) = 2 / 3 := by
  obtain ⟨I,inst,p,C,hp,hs,hc,hm⟩ := parity _ _ (loopless P a b hl) (split_bundles P a b hl h hb)
  refine ⟨I,inst,p,fun i e => C i (.inl e),⟨hp,hs,
    fun i => project P a b hl _ (hc i),fun e => hm (.inl e)⟩,?_,?_⟩
  · exact fun i v hv => selected_pair P a b h _ (hc i) v
      (card_pos.mp (by rw [hv]; decide)) hv
  intro v hv
  apply Eq.trans _ (hm (.inr ⟨v,hv⟩))
  exact sum_congr rfl fun i _ => by rw [flag_eq P a b h _ (hc i) v hv]

end
end Gap.Missing

namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

def Equipped (P : V → Finset E) (S : Finset V) {I : Type} [Fintype I] (p : I → ℝ)
    (B : I → E → Bool) :=
  (∀ i v, v ∈ S → (P v).card = 2 → ∃ e ∈ P v, B i e = true) ∧
  ∀ v ∈ S, (P v).Nonempty → (∑ i, if flag (P v) (B i) then p i else 0) = 2/3

def GateCan (G : SimpleGraph V) (a b : E → V) (S R : Finset V) (rank : V → ℕ)
    (budget : ℝ) : Prop :=
  ∃ P : V → Finset E, Bundle P a b ∧
    ∀ {I : Type} [Fintype I] (p : I → ℝ) (B : I → E → Bool),
    SiteLaw a b S p B → Equipped P S p B → ∃ M : I → Piece V,
      (∀ i, Local G a b S R rank (B i) (M i)) ∧
      ∑ i, p i * (3 * length (M i)) ≤ budget

theorem Can.gate {cost : ℝ} (h : Can G a b S R rank cost) :
    GateCan G a b S R rank cost := by
  obtain ⟨P,hP,hh⟩ := h
  refine ⟨P,fun v hv => (hP v hv).2,?_⟩
  intro I inst p B hw he
  exact hh p B hw fun i v hv hn => he.1 i v hv (hP v hn).1

variable {K : Type} [Fintype K] [DecidableEq K] {cell root : K → Finset V}
  {owner : V → K} {base : V}

theorem simultaneous (hc : ∀ v k, v ∈ cell k ↔ owner v = k)
    (hr : ∀ k, root k ⊆ {base})
    (hord : ∀ k, ∀ v ∈ cell k, ∀ w ∈ cell k, rank v = rank w)
    (hl : ∀ e, a e ≠ b e) (hb : noBridge a b)
    (cost : K → ℝ) (h : ∀ k, GateCan G a b (cell k) (root k) rank (cost k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ ∑ k, cost k := by
  unfold GateCan at h
  choose P hP hM using h
  let Q (v : V) := P (owner v) v
  have hQ : Bundle Q a b := fun v => hP (owner v) v
  obtain ⟨I,inst,p,B,law,hh,hm⟩ := bundles Q a b hl hQ hb
  have hp := law.pos
  have hs := law.prob
  have he := law.even
  have hit (k : K) : Equipped (P k) (cell k) p B := by
    constructor
    · intro i v hv
      rw [← (hc _ _).mp hv]
      exact hh i v
    intro v hv
    rw [← (hc _ _).mp hv]
    exact hm v
  choose M hloc hcost using fun k => hM k p B (law.restrict _) (hit k)
  let N (i : I) (k : K) := M k i
  have hn : (univ : Finset I).Nonempty := by
    by_contra! hn
    simp [hn] at hs
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => 3 * length (total (N i))) hn
  refine ⟨_,combine hc hr hord (he i) (N i) (fun k => hloc k i),?_⟩
  calc
    _ = (∑ j, p j) * (3 * length (total (N i))) := by rw [hs,one_mul]
    _ ≤ ∑ j, p j * (3 * length (total (N j))) := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi _ hj) (hp j)
    _ = ∑ k, ∑ j, p j * (3 * length (N j k)) := by
      simp only [sum_length,mul_sum]
      exact sum_comm
    _ ≤ _ := sum_le_sum fun k _ => hcost k

end
end Gap.Accounts
