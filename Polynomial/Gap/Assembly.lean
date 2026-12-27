import Gap.Reduction

/-! # Assembly and averaging for Section 13

Each account contributes a multiset of physical edges. The parity of a
contribution is determined by its assigned auxiliary incidences. Each
auxiliary incidence is assigned once. The two ends of a zero-length stem
can have the same physical site. Each nonroot vertex has a route along
used edges to a vertex of smaller rank. Ranks are fixed before sampling.
-/
open Finset
noncomputable section
namespace Gap

variable {V A E K : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  [Fintype E] [Fintype K] {G : SimpleGraph V}

namespace Assembly

abbrev Piece (V : Type) := V → V → ℕ

def total (M : K → Piece V) : Piece V := fun i j => ∑ k, M k i j

omit [DecidableEq V] in
theorem sum_length (M : K → Piece V) : length (total M) = ∑ k, length (M k) := by
  unfold length deg total
  simp only [Nat.cast_sum]
  simp_rw [show ∀ i, (∑ j, ∑ k, (M k i j : ℝ)) = ∑ k, ∑ j, (M k i j : ℝ)
    from fun i => sum_comm]
  rw [sum_comm, sum_div]

inductive Route (M : K → Piece V) : V → V → Prop where
  | start (v : V) : Route M v v
  | step {u v w : V} : Route M u v → (k : K) → 0 < M k v w → Route M u w

theorem no_escape {M : K → Piece V} {S : Finset V} (hcut : cut (total M) S = 0)
    {i j : V} (hi : i ∈ S) (hr : Route M i j) : j ∈ S := by
  induction hr with
  | start => exact hi
  | @step v w _ k h ih =>
    by_contra hw
    have hpos : 0 < cut (total M) S := sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨v,ih,sum_pos' (fun _ _ => Nat.zero_le _) ⟨w,mem_compl.mpr hw,
        sum_pos' (fun _ _ => Nat.zero_le _) ⟨k,mem_univ _,h⟩⟩⟩
    omega

theorem connected {M : K → Piece V} (hsym : ∀ k i j, M k i j = M k j i)
    (root : V) (rank : V → ℕ)
    (hr : ∀ v, v ≠ root → ∃ w, rank w < rank v ∧ Route M v w)
    (S : Finset V) (hne : S.Nonempty) (hS : S ≠ univ) : 0 < cut (total M) S := by
  have key (T : Finset V) (ht : T.Nonempty) (h : cut (total M) T = 0) : root ∈ T := by
    obtain ⟨v,hv,hmin⟩ := exists_min_image T rank ht
    by_contra hout
    obtain ⟨w,hw,hrw⟩ := hr v (ne_of_mem_of_not_mem hv hout)
    exact hw.not_ge (hmin w (no_escape h hv hrw))
  by_contra! hz
  have h' := Nat.eq_zero_of_le_zero hz
  have h'' : cut (total M) Sᶜ = 0 := by
    rw [← h',cut,compl_compl,cut,sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => hsym k i j
  exact (mem_compl.mp (key Sᶜ (by rw [← ne_empty_iff_nonempty]; simpa using hS) h''))
    (key S hne h')

open Labelled
variable [DecidableEq K]

def boundary (a b : E → A) (site : A → V) (owner : A → E → K) (C : E → Bool)
    (k : K) (v : V) : ℕ :=
  ∑ u ∈ univ.filter (fun u => site u = v),
    ∑ e ∈ (inc a b u).filter (fun e => owner u e = k), if C e then 1 else 0

theorem even (M : K → Piece V) (a b : E → A) (site : A → V) (owner : A → E → K)
    (C : E → Bool) (hc : ∀ u, Even ((inc a b u).filter fun e => C e).card)
    (hpar : ∀ k v, Even (deg (M k) v + boundary a b site owner C k v))
    (v : V) : Even (deg (total M) v) := by
  have hsum : Even (∑ k, boundary a b site owner C k v) := by
    unfold boundary
    rw [sum_comm]
    apply even_sum
    intro u _
    rw [sum_fiberwise,← card_filter]
    exact hc u
  have h := even_sum (s:=univ) _ (fun k _ => hpar k v)
  rw [sum_add_distrib] at h
  unfold deg total
  rw [sum_comm]
  exact (Nat.even_add.mp h).mpr hsum

structure Realization (G : SimpleGraph V) (a b : E → A) (site : A → V)
    (owner : A → E → K) (root : V) (rank : V → ℕ)
    (C : E → Bool) (M : K → Piece V) : Prop where
  symm : ∀ k i j, M k i j = M k j i
  host : ∀ k i j, ¬ G.Adj i j → M k i j = 0
  parity : ∀ k v, Even (deg (M k) v + boundary a b site owner C k v)
  exits : ∀ v, v ≠ root → ∃ w, rank w < rank v ∧ Route M v w

theorem Realization.tour {a b : E → A} {site : A → V} {owner : A → E → K}
    {root : V} {rank : V → ℕ} {C : E → Bool} {M : K → Piece V}
    (r : Realization G a b site owner root rank C M)
    (hc : ∀ u, Even ((inc a b u).filter fun e => C e).card) : Tour G (total M) :=
  ⟨fun i j => sum_congr rfl fun k _ => r.symm k i j,
   fun i j h => sum_eq_zero fun k _ => r.host k i j h,
   even M a b site owner C hc r.parity,connected r.symm root rank r.exits⟩

/-- Local obligations are checked for a *single* joint distribution. An
account can group several pieces when their estimates share a credit. -/
structure Plan (G : SimpleGraph V) (C : Cover G) (saving : ℝ) (A E K : Type)
    [Fintype A] [DecidableEq A] [Fintype E] [Fintype K] [DecidableEq K] where
  a : E → A
  b : E → A
  loopless : ∀ e, a e ≠ b e
  bridgeless : noBridge a b
  site : A → V
  owner : A → E → K
  root : V
  rank : V → ℕ
  credit : K → ℝ
  budget : ∑ k, credit k ≤ 4 * (Fintype.card V : ℝ) + 2 * C.defect - saving
  expand : ∀ {I : Type} [Fintype I] (p : I → ℝ) (B : I → E → Bool),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∀ i v, Even ((inc a b v).filter fun e => B i e).card ∧
      ((inc a b v).card = 3 → ((inc a b v).filter fun e => B i e).card = 2)) →
    (∀ e, (∑ i, if B i e then p i else 0) = 2 / 3) →
    ∃ M : I → K → Piece V, (∀ i, Realization G a b site owner root rank (B i) (M i)) ∧
      ∀ k, ∑ i, p i * (3 * length (M i k)) ≤ credit k

theorem Plan.tour {C : Cover G} {saving : ℝ} (P : Plan G C saving A E K) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (Fintype.card V : ℝ) + 2 * C.defect - saving := by
  obtain ⟨I,inst,p,B,hp,hs,hB,hm⟩ := parity P.a P.b P.loopless P.bridgeless
  obtain ⟨M,hM,hc⟩ := P.expand p B hp hs hB hm
  have hn : (univ : Finset I).Nonempty := by
    by_contra! h
    simp [h] at hs
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => 3 * length (total (M i))) hn
  refine ⟨_,(hM i).tour (fun v => (hB i v).1),?_⟩
  calc
    _ = (∑ j, p j) * (3 * length (total (M i))) := by rw [hs,one_mul]
    _ ≤ ∑ j, p j * (3 * length (total (M j))) := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi _ hj) (hp j)
    _ = ∑ k, ∑ j, p j * (3 * length (M j k)) := by
      simp only [sum_length,mul_sum]
      exact sum_comm
    _ ≤ ∑ k, P.credit k := sum_le_sum fun k _ => hc k
    _ ≤ _ := P.budget

def HasPlan (C : Cover G) (s : ℝ) : Prop :=
  ∃ (A E K : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype E)
    (_ : Fintype K) (_ : DecidableEq K), Nonempty (Plan G C s A E K)

def Plans (s : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    4 ≤ Fintype.card V → TwoConnected G → ∀ C : Cover G, HasPlan C s

theorem rounding (h : Plans 4) : CoverRounding := by
  intro V _ _ G hn hg C
  obtain ⟨_,_,_,_,_,_,_,_,⟨P⟩⟩ := h G hn hg C
  obtain ⟨t,ht,hcost⟩ := P.tour
  exact ⟨t,ht,by linarith⟩

theorem ratio (h : Plans 0) : integralityRatio (fun _ => True) = 4 / 3 := by
  apply ratio_of_weak_rounding
  intro V _ _ G hn hg C
  obtain ⟨_,_,_,_,_,_,_,_,⟨P⟩⟩ := h G hn hg C
  obtain ⟨t,ht,hcost⟩ := P.tour
  exact ⟨t,ht,by linarith⟩

end Assembly
end Gap
