import Gap.Terminal
import Gap.Ratio
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# A sufficient condition for the strict two-terminal saving

A simple s–t path of more than 2n/3 edges suffices. Double one edge for
each vertex not on the path. Combine this open state with the closed
subcubic bound, using integrality in the last step. The proof also allows
one vertex of arbitrary degree and places no degree restriction on the
terminals beyond membership in that graph class.
-/
noncomputable section
namespace Gap
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {s t u v : V} {A : Finset V} {m : V → V → ℕ}

namespace Terminal

private def addEdge (m : V → V → ℕ) (u v : V) (k : ℕ) (i j : V) : ℕ :=
  m i j + (if j = v then if i = u then k else 0 else 0) +
    (if j = u then if i = v then k else 0 else 0)

private theorem add_length (m : V → V → ℕ) (u v : V) (k : ℕ) :
    length (addEdge m u v k) = length m + k := by
  simp [length,deg,addEdge,sum_add_distrib]
  ring

private theorem add_deg (m : V → V → ℕ) (u v i : V) (k : ℕ) :
    deg (addEdge m u v k) i =
      deg m i + (if i = u then k else 0) + (if i = v then k else 0) := by
  simp [deg,addEdge,sum_add_distrib]

private theorem add_cut (m : V → V → ℕ) (u v : V) (k : ℕ) (S : Finset V) :
    cut (addEdge m u v k) S =
      cut m S + if (u ∈ S ↔ v ∈ S) then 0 else k := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [cut,addEdge,sum_add_distrib,hu,hv]

private structure Partial (G : SimpleGraph V) (s t : V) (A : Finset V) (m : V → V → ℕ) :
    Prop where
  symm : ∀ i j, m i j = m j i
  supp : ∀ i j, ¬ G.Adj i j → m i j = 0
  parity : ∀ i, Even (deg m i + (if i = s then 1 else 0) + (if i = t then 1 else 0))
  linked : ∀ S, cut m S = 0 → ∀ i ∈ A, (i ∈ S ↔ t ∈ S)

private theorem step (h : Partial G s t A m) (huv : G.Adj u v) (hv : v ∈ A)
    (k : ℕ) (hk : 0 < k) (r : V)
    (hp : ∀ i, Even (deg (addEdge m u v k) i +
      (if i = r then 1 else 0) + (if i = t then 1 else 0))) :
    Partial G r t (insert u A) (addEdge m u v k) := by
  refine ⟨?_,?_,hp,?_⟩
  · intro i j
    unfold addEdge
    rw [h.symm i j]
    split_ifs <;> omega
  · intro i j hij
    have := huv.symm
    unfold addEdge
    rw [h.supp i j hij]
    split_ifs <;> grind
  · intro S hcut i hi
    rw [add_cut] at hcut
    have hz : cut m S = 0 := by omega
    rcases mem_insert.mp hi with rfl|hi
    · have he : i ∈ S ↔ v ∈ S := by
        split at hcut
        · assumption
        · omega
      exact he.trans (h.linked S hz v hv)
    · exact h.linked S hz i hi

private theorem of_walk (p : G.Walk s t) :
    ∃ m, Partial G s t p.support.toFinset m ∧ length m = p.length := by
  induction p with
  | nil =>
    refine ⟨0,⟨by simp,by simp,?_,?_⟩, by simp [length,deg]⟩
    · intro i
      simp only [deg, Pi.zero_apply, sum_const_zero]
      rw [Nat.even_iff]
      split <;> omega
    · intro S _ i hi
      simp at hi
      rw [hi]
  | @cons u v t huv p ih =>
    obtain ⟨m,hm,hl⟩ := ih
    rw [SimpleGraph.Walk.support_cons,List.toFinset_cons]
    refine ⟨_, step hm huv (List.mem_toFinset.mpr p.start_mem_support) 1 (by decide) u ?_, ?_⟩
    · intro i
      have h := hm.parity i
      rw [add_deg]
      rw [Nat.even_iff] at h ⊢
      split_ifs at * <;> omega
    · simp [add_length,hl]

private theorem add_leaf (h : Partial G s t A m) (huv : G.Adj u v) (hv : v ∈ A) :
    Partial G s t (insert u A) (addEdge m u v 2) := by
  apply step h huv hv 2 (by decide)
  intro i
  have hi := h.parity i
  rw [add_deg]
  rw [Nat.even_iff] at hi ⊢
  split_ifs at * <;> omega

private theorem complete (h : Partial G s t univ m) (hst : s ≠ t) :
    OpenTour G s t m := by
  refine ⟨h.symm,h.supp,?_,?_⟩
  · intro i
    have hi := h.parity i
    rw [Nat.even_iff] at hi
    rw [Nat.odd_iff]
    by_cases hs : i = s
    · have ht : i ≠ t := hs ▸ hst
      rw [ite_eq_left hs, ite_eq_right ht] at hi
      exact iff_of_true (by omega) (Or.inl hs)
    by_cases ht : i = t
    · rw [ite_eq_right hs, ite_eq_left ht] at hi
      exact iff_of_true (by omega) (Or.inr ht)
    · rw [ite_eq_right hs, ite_eq_right ht] at hi
      exact iff_of_false (by omega) (not_or.mpr ⟨hs,ht⟩)
  · intro S hs hp
    obtain ⟨i,hi⟩ := hs
    by_contra! he
    have hj := h.linked S (Nat.eq_zero_of_le_zero he)
    exact hp (eq_univ_of_forall fun j => (hj j (mem_univ _)).mpr
      ((hj i (mem_univ _)).mp hi))

/-- Complete a connecting walk, doubling one edge per missing vertex. -/
theorem complete_walk (hG : TwoConnected G) (hst : s ≠ t) (p : G.Walk s t) :
    ∃ m, OpenTour G s t m ∧ length m + 2 * (p.support.toFinset.card : ℝ) =
      p.length + 2 * (Fintype.card V : ℝ) := by
  let P (S : Finset V) := s ∈ S ∧ t ∈ S ∧ ∃ m, Partial G s t S m ∧
    length m + 2 * (p.support.toFinset.card : ℝ) = p.length + 2 * (S.card : ℝ)
  obtain ⟨m,hm,hc⟩ := of_walk p
  have hstart : P p.support.toFinset :=
    ⟨List.mem_toFinset.mpr p.start_mem_support, List.mem_toFinset.mpr p.end_mem_support,
      m, hm, by rw [hc]⟩
  obtain ⟨S,⟨hs,ht,y,hy,he⟩,hmax⟩ := Numbering.maximal_set P ⟨_,hstart⟩
  have hall : S = univ := by
    by_contra h
    have hne : Sᶜ.Nonempty := by rw [← ne_empty_iff_nonempty]; simpa using h
    obtain ⟨u,hu,v,hv,_,huv⟩ := hG s Sᶜ (by simp [hs]) hne ⟨t, by simp [ht],hst.symm⟩
    have hnew : u ∉ S := mem_compl.mp hu
    have hv' : v ∈ S := by simpa using hv
    have hnext : P (insert u S) := by
      refine ⟨mem_insert_of_mem hs, mem_insert_of_mem ht, _, add_leaf hy huv hv', ?_⟩
      rw [add_length, card_insert_of_notMem hnew, Nat.cast_add, Nat.cast_one]
      norm_num
      linarith
    have hb := hmax _ hnext
    rw [card_insert_of_notMem hnew] at hb
    omega
  subst S
  exact ⟨y,complete hy hst,by simpa using he⟩

end Terminal

/-- The strict estimate in Section 8 for pieces with a long terminal path.
The threshold is measured in edges. In particular any spanning terminal
path suffices on four or more vertices. -/
theorem two_terminal_strict_long_path (hG : TwoConnected G) (hd : OneHigh G)
    (hst : s ≠ t) (p : G.Walk s t) (hp : p.IsPath)
    (hlong : 2 * Fintype.card V < 3 * p.length) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  have hcard : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support]
  have hle := card_le_univ p.support.toFinset
  have hn : 4 ≤ Fintype.card V := by omega
  obtain ⟨o, ho, he⟩ := Terminal.complete_walk hG hst p
  obtain ⟨c, hc, hb⟩ := oneHigh_block G hn hG hd
  obtain ⟨n, hcn⟩ := hc.length_nat
  rw [hcard, Nat.cast_add, Nat.cast_one] at he
  rw [hcn] at hb
  have hb' : 3 * n + 2 ≤ 4 * Fintype.card V := by
    exact_mod_cast (show 3 * (n : ℝ) + 2 ≤ 4 * (Fintype.card V : ℝ) by linarith)
  have hshort : (n : ℝ) + 2 ≤ 2 * p.length := by
    exact_mod_cast (show n + 2 ≤ 2 * p.length by omega)
  exact ⟨c, o, hc, ho, by linarith⟩

end Gap
