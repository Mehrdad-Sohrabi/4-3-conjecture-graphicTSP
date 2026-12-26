import Gap.MissingSites
import Gap.Assembly

/-! # Simultaneous local rounding

Each label is charged to the cell of its tail. Local rules may independently
reverse internal edges. Before sampling they register their safe pairs.
Every rule must work for any common parity law meeting those requests. -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly
open scoped Classical
noncomputable section

variable {V E K I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype K] [DecidableEq K] [Fintype I] {G : SimpleGraph V} {a b : E → V}

def bill (a b : E → V) (S : Finset V) (C : E → Bool) (v : V) :=
  ((inc a b v).filter (fun e => a e ∈ S ∧ C e)).card

structure Local (G : SimpleGraph V) (a b : E → V) (S R : Finset V) (rank : V → ℕ)
    (C : E → Bool) (m : Piece V) : Prop where
  symm : ∀ i j, m i j = m j i
  host : ∀ i j, ¬ G.Adj i j → m i j = 0
  parity : ∀ i, Even (deg m i + bill a b S C i)
  escape : ∀ T ⊆ S, T.Nonempty → Disjoint T R →
    ∃ i ∈ T, ∃ j ∉ T, 0 < m i j ∧ (j ∈ S ∨ rank j < rank i)

structure Law (a b : E → V) (p : I → ℝ) (B : I → E → Bool) : Prop where
  pos : ∀ i, 0 ≤ p i
  prob : ∑ i, p i = 1
  even : ∀ i v, Even ((inc a b v).filter fun e => B i e).card
  marginal : ∀ e, (∑ i, if B i e then p i else 0) = 2/3

structure SiteLaw (a b : E → V) (S : Finset V) (p : I → ℝ) (B : I → E → Bool) : Prop where
  pos : ∀ i, 0 ≤ p i
  prob : ∑ i, p i = 1
  even : ∀ i v, Even ((inc a b v).filter fun e => B i e).card
  marginal : ∀ e, a e ∈ S → (∑ i, if B i e then p i else 0) = 2/3

omit [Fintype V] [DecidableEq E] in
lemma Law.restrict {p : I → ℝ} {B : I → E → Bool} (h : Law a b p B) (S : Finset V) :
    SiteLaw a b S p B := ⟨h.pos,h.prob,h.even,fun e _ => h.marginal e⟩

omit [Fintype V] [DecidableEq E] in
lemma SiteLaw.shrink {p : I → ℝ} {B : I → E → Bool} {S T : Finset V}
    (h : SiteLaw a b S p B) (hs : T ⊆ S) :
    SiteLaw a b T p B := ⟨h.pos,h.prob,h.even,fun e he => h.marginal e (hs he)⟩

omit [Fintype E] [DecidableEq E] in
theorem mean_direct {I : Type} [Fintype I] (p : I → ℝ) (B : I → E → Bool)
    (hs : ∑ i, p i = 1) (R : E → Bool) (e : E) (hm : (∑ i, if B i e then p i else 0) = 2 / 3) :
    (∑ i, p i * (3 * (copies R (B i) e : ℝ))) = price R e := by
  cases hr : R e
  · have h : (∑ i, p i * (3 * (copies R (B i) e : ℝ))) =
        3 * ∑ i, if B i e then p i else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      cases hb : B i e <;> simp [copies,hb,hr,mul_comm]
    rw [h,hm]
    norm_num [price,hr]
  · have h : (∑ i, p i * (3 * (copies R (B i) e : ℝ))) =
        6 * ∑ i, p i - 3 * ∑ i, if B i e then p i else 0 := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      cases hb : B i e <;> norm_num [copies,hb,hr] <;> ring
    rw [h,hm,hs]
    norm_num [price,hr]

def Hit (P : V → Finset E) (S : Finset V) (B : I → E → Bool) : Prop :=
  ∀ i v, v ∈ S → (P v).Nonempty → ∃ e ∈ P v, B i e = true

def Can (G : SimpleGraph V) (a b : E → V) (S R : Finset V) (rank : V → ℕ)
    (budget : ℝ) : Prop :=
  ∃ P : V → Finset E, Legal P a b ∧
    ∀ {I : Type} [Fintype I] (p : I → ℝ) (B : I → E → Bool),
    SiteLaw a b S p B → Hit P S B → ∃ M : I → Piece V,
      (∀ i, Local G a b S R rank (B i) (M i)) ∧
      ∑ i, p i * (3 * length (M i)) ≤ budget

variable {cell root : K → Finset V} {rank : V → ℕ} {owner : V → K} {base : V}

omit [DecidableEq E] in
theorem combine (hc : ∀ v k, v ∈ cell k ↔ owner v = k)
    (hr : ∀ k, root k ⊆ {base})
    (hord : ∀ k, ∀ v ∈ cell k, ∀ w ∈ cell k, rank v = rank w)
    {C : E → Bool} (he : ∀ v, Even ((inc a b v).filter fun e => C e).card)
    (M : K → Piece V) (h : ∀ k, Local G a b (cell k) (root k) rank C (M k)) :
    Tour G (total M) := by
  refine ⟨fun i j => sum_congr rfl fun k _ => (h k).symm i j,
    fun i j hij => sum_eq_zero fun k _ => (h k).host i j hij,?_,?_⟩
  · intro v
    have hs : (∑ k, bill a b (cell k) C v) = ((inc a b v).filter fun e => C e).card := by
      simp only [bill,card_filter,hc]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      cases C e <;> simp
    have hp := even_sum (s:=univ) _ (fun k _ => (h k).parity v)
    rw [sum_add_distrib,hs] at hp
    unfold deg total
    rw [sum_comm]
    exact (Nat.even_add.mp hp).mpr (he _)
  intro T ht hT
  have key (U : Finset V) (hu : U.Nonempty) (hz : cut (total M) U = 0) : base ∈ U := by
    obtain ⟨v,hv,hl⟩ := exists_min_image U rank hu
    let k := owner v
    have hi : v ∈ cell k := (hc _ _).mpr rfl
    by_contra hn
    obtain ⟨x,hx,y,hy,hxy,hor⟩ := (h k).escape (U ∩ cell k) inter_subset_right
      ⟨v,mem_inter.mpr ⟨hv,hi⟩⟩ (disjoint_left.mpr fun _ hu' hr' =>
        hn ((mem_singleton.mp (hr k hr')) ▸ (mem_inter.mp hu').1))
    have hyu := no_escape hz (mem_inter.mp hx).1 (.step (.start _) k hxy)
    exact hor.elim (fun hh => hy (mem_inter.mpr ⟨hyu,hh⟩)) fun hh =>
      hh.not_ge ((hord k x (mem_inter.mp hx).2 v hi).le.trans (hl _ hyu))
  by_contra! hz
  have h' := Nat.eq_zero_of_le_zero hz
  have h'' : cut (total M) Tᶜ = 0 := by
    rw [← h',cut,compl_compl,cut,sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => (h k).symm i j
  exact (mem_compl.mp (key Tᶜ (by rw [← ne_empty_iff_nonempty]; simpa using hT) h''))
    (key T ht h')

theorem assemble (hc : ∀ v k, v ∈ cell k ↔ owner v = k)
    (hr : ∀ k, root k ⊆ {base})
    (hord : ∀ k, ∀ v ∈ cell k, ∀ w ∈ cell k, rank v = rank w)
    (hl : ∀ e, a e ≠ b e) (hb : noBridge a b)
    (cost : K → ℝ) (h : ∀ k, Can G a b (cell k) (root k) rank (cost k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ ∑ k, cost k := by
  unfold Can at h
  choose P hP hM using h
  let Q (v : V) := P (owner v) v
  have hQ : Legal Q a b := fun v => hP (owner v) v
  obtain ⟨I,inst,p,B,hp,hs,he,hh,hm⟩ := joint Q a b hl hQ hb
  have law : Law a b p B := ⟨hp,hs,he,hm⟩
  have hit (k : K) : Hit (P k) (cell k) B := by
    intro i v hv
    rw [← (hc _ _).mp hv]
    exact hh i v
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
