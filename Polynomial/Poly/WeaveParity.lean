import Poly.WeaveCheck

/-! # Cancelling boundary loads and connecting the selected matrices

The correctness argument for splicing uses only a partition and descending
levels. It also applies to proposals unrelated to a subcubic cover.
-/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Gap.Assembly

variable {K : Type} [Fintype K] [DecidableEq K] {owner : Fin n → K}
  {cells : K → Finset (Fin n)} {lists : K → List ℕ}
  {d : Border} {m : K → Piece (Fin n)}

theorem border_even (hn : ∀ i : Fin n, ∀ k, i.val ∈ lists k ↔ owner i = k)
    (hd : ∀ e ∈ d, e.1 < n) (i : Fin n) :
    Even (∑ k, due d (lists k) i.val) := by
  induction d with
  | nil => simp [due]
  | cons e d ih =>
    have ih' := ih (fun z hz => hd z (List.mem_cons_of_mem _ hz))
    have split (k : K) : due (e::d) (lists k) i.val =
        due [e] (lists k) i.val + due d (lists k) i.val := by
      unfold due
      rw [show e::d = [e] ++ d from rfl,List.filter_append,List.length_append]
    simp only [split,sum_add_distrib]
    refine Even.add ?_ ih'
    by_cases he : e.2 = i.val
    · let u : Fin n := ⟨e.1,hd e List.mem_cons_self⟩
      have h₁ (k) : (lists k).contains e.1 = decide (owner u = k) := by
        rw [Bool.eq_iff_iff,List.contains_iff_mem,decide_eq_true_eq]
        exact hn u k
      have h₂ (k) : (lists k).contains i.val = decide (owner i = k) := by
        rw [Bool.eq_iff_iff,List.contains_iff_mem,decide_eq_true_eq]
        exact hn i k
      by_cases ho : owner u = owner i
      · simp only [due,List.filter_cons,he,beq_self_eq_true,Bool.true_and,h₁,h₂,ho,bne_self_eq_false]
        simp
      have cost (k) : due [e] (lists k) i.val =
          (if owner u = k then 1 else 0) + (if owner i = k then 1 else 0) := by
        unfold due
        simp only [List.filter_cons,he,beq_self_eq_true,Bool.true_and,h₁,h₂]
        by_cases ha : owner u = k
        · subst k
          simp [Ne.symm ho]
        by_cases hb : owner i = k <;> simp [ha,hb]
      simp only [cost,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
      exact ⟨1,rfl⟩
    simp [due,he]

omit [Fintype K] [DecidableEq K] in
theorem descending (hc : ∀ i k, i ∈ cells k ↔ owner i = k)
    (hr : ∀ k, ∀ i ∈ cells k, ∀ j ∈ cells k, h i = h j)
    (hm : ∀ k, Escape (cells k) base h (m k))
    (i : Fin n) (hi : i ≠ base) :
    let rank (u : Fin n) := if u = base then 0 else h u + 1
    ∃ j, rank j < rank i ∧ Route m i j := by
  intro rank
  let k := owner i
  let T := (cells k).filter (Route m i)
  have hmem : i ∈ cells k := (hc _ _).mpr rfl
  by_cases hb : base ∈ T
  · exact ⟨base,by simp [rank,hi],(mem_filter.mp hb).2⟩
  obtain ⟨u,hu,v,hv,he,hor⟩ := hm k T (filter_subset _ _)
    ⟨i,mem_filter.mpr ⟨hmem,.start i⟩⟩ hb
  have hp : Route m i v := .step (mem_filter.mp hu).2 k he
  have hl := hor.resolve_left fun h' => hv (mem_filter.mpr ⟨h',hp⟩)
  rw [hr k u (mem_filter.mp hu).1 i hmem] at hl
  refine ⟨v,?_,hp⟩
  by_cases hvb : v = base <;> simp [rank,hi,hvb,hl]

theorem glue (hc : ∀ i k, i ∈ cells k ↔ owner i = k)
    (hr : ∀ k, ∀ i ∈ cells k, ∀ j ∈ cells k, h i = h j)
    (hn : ∀ k, elems n (lists k) = cells k) (hd : ∀ e ∈ p.2.2, e.1 < n)
    (hm : ∀ k, Feasible G base h (cells k) (load n p (lists k)) (m k)) :
    Gap.Tour G (total m) := by
  refine ⟨fun i j => sum_congr rfl fun k _ => (hm k).symm i j,
    fun i j hij => sum_eq_zero fun k _ => (hm k).host i j hij,?_,?_⟩
  · intro i
    have he := border_even (lists:=lists) (owner:=owner)
      (fun i k => by rw [← mem_elems (i:=i),hn,hc]) hd i
    have hp := even_sum (s:=univ) _ (fun k _ => (hm k).parity i)
    rw [sum_add_distrib] at hp
    unfold deg total
    rw [sum_comm]
    exact (Nat.even_add.mp hp).mpr he
  exact Assembly.connected (fun k => (hm k).symm) base
    (fun i => if i = base then 0 else h i + 1) (descending hc hr (fun k => (hm k).out))

end Poly.Weave
