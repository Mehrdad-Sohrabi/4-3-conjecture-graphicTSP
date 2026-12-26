import Gap.LineCover
import Gap.Replacement
import Gap.RingLines

/-! # Connecting even components at a cost of two per merge
This case requires only connectedness of the host, and works for any
prescribed initial even multigraph, including isolated vertices.
-/
noncomputable section
open Finset
open scoped Classical
namespace Gap.Patch
open Slots Replacement
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {m : V → V → ℕ} {A P : Finset V} {u v : V}

def Stable (m : V → V → ℕ) (S : Finset V) : Prop :=
  ∀ i j, 0 < m i j → (i ∈ S ↔ j ∈ S)

def Same (m : V → V → ℕ) (i j : V) := ∀ S, Stable m S → (i ∈ S ↔ j ∈ S)

def Hits (m : V → V → ℕ) (P : Finset V) :=
  ∀ S, Stable m S → S.Nonempty → ∃ u ∈ S, u ∈ P

structure EvenParts (G : SimpleGraph V) (m : V → V → ℕ) : Prop where
  symm : ∀ i j, m i j = m j i
  supp : ∀ i j, ¬ G.Adj i j → m i j = 0
  even : ∀ i, Even (deg m i)

theorem EvenParts.join (h : EvenParts G m) (huv : G.Adj u v) :
    EvenParts G (link m u v 2) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    unfold link
    rw [h.symm i j]
    split_ifs <;> omega
  · intro i j hij
    have := huv.symm
    unfold link
    rw [h.supp i j hij]
    split_ifs <;> grind
  · intro i
    rw [link_deg,Nat.even_iff]
    have := Nat.even_iff.mp (h.even i)
    split_ifs <;> omega

theorem EvenParts.stable (h : EvenParts G m) (hz : cut m A = 0) :
    Stable m A := by
  have stay (i j : V) (hp : 0 < m i j) (hi : i ∈ A) : j ∈ A := by
    by_contra hj
    have : 0 < cut m A := sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨i,hi,sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_compl.mpr hj,hp⟩⟩
    omega
  intro i j hp
  exact ⟨stay i j hp,stay j i (by rw [h.symm];exact hp)⟩

omit [DecidableEq V] in
theorem Hits.rep (h : Hits m P) (v : V) : ∃ i ∈ P, Same m v i := by
  let S := univ.filter (Same m v)
  have hs : Stable m S := by
    intro i j hij
    simp only [S,mem_filter,mem_univ,true_and]
    exact ⟨fun hi A ha => (hi A ha).trans (ha i j hij),
      fun hj A ha => (hj A ha).trans (ha i j hij).symm⟩
  obtain ⟨i,hi,hp⟩ := h S hs ⟨v,mem_filter.mpr ⟨mem_univ _,fun _ _ => Iff.rfl⟩⟩
  exact ⟨i,hp,(mem_filter.mp hi).2⟩

theorem merge (h : Hits m P) (hs : Stable m A) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ i ∈ P, Hits (link m u v 2) (P.erase i) := by
  obtain ⟨i,hi,hui⟩ := h.rep u
  obtain ⟨j,hj,hvj⟩ := h.rep v
  have hji : j ≠ i := fun he => hv ((hvj _ hs).mpr (he.symm ▸ (hui _ hs).mp hu))
  refine ⟨i,hi,?_⟩
  intro S hS hn
  have hm : Stable m S := fun a b he => hS a b (by unfold link;omega)
  obtain ⟨z,hz,hp⟩ := h _ hm hn
  by_cases he : z = i
  · subst z
    have hUV := hS u v (by simp [link])
    exact ⟨j,(hvj _ hm).mp (hUV.mp ((hui _ hm).mpr hz)),mem_erase.mpr ⟨hji,hj⟩⟩
  exact ⟨z,hz,mem_erase.mpr ⟨he,hp⟩⟩

theorem patch {m : V → V → ℕ} {P : Finset V} (hg : G.Connected) (h : EvenParts G m) (hp : Hits m P) :
    ∃ t, Tour G t ∧ length t ≤ length m + 2 * ((P.card : ℝ) - 1) := by
  by_cases hc : ∀ S : Finset V, S.Nonempty → S ≠ univ → 0 < cut m S
  · obtain ⟨r⟩ := hg.nonempty
    obtain ⟨i,hi,_⟩ := hp.rep r
    have hl : (1:ℝ) ≤ P.card := by
      exact_mod_cast (card_pos.mpr (show P.Nonempty from ⟨_,hi⟩))
    exact ⟨m,⟨h.symm,h.supp,h.even,hc⟩,by linarith⟩
  push Not at hc
  obtain ⟨S,⟨i,hi⟩,hn,hz⟩ := hc
  obtain ⟨u,hu,v,hv,huv⟩ := Forest.crossing hg hi hn
  obtain ⟨j,hj,hm⟩ := merge hp (h.stable (Nat.eq_zero_of_le_zero hz)) hu hv
  obtain ⟨t,ht,htc⟩ := patch hg (h.join huv) hm
  refine ⟨t,ht,?_⟩
  have hl : (1:ℕ) ≤ P.card := card_pos.mpr ⟨_,hj⟩
  rw [link_length,card_erase_of_mem hj,Nat.cast_sub hl] at htc
  push_cast at htc
  linarith
termination_by P.card
decreasing_by exact card_erase_lt_of_mem hj

variable {F : SimpleGraph V}

/-- A cycle packing on A, with uncovered vertices treated as isolates. -/
theorem packed (hg : G.Connected) (hf : F ≤ G)
    (hd : ∀ v, (neigh F v).card = if v ∈ A then 2 else 0) (hp : CycleHit F P) :
    ∃ t, Tour G t ∧ length t ≤ A.card + 2 * (P.card + (Aᶜ.card : ℝ) - 1) := by
  let m := fun i j => if F.Adj i j then (1 : ℕ) else 0
  have degree (i : V) : deg m i = if i ∈ A then 2 else 0 := by
    rw [← hd]
    simp only [m,deg,neigh,card_filter]
  have h : EvenParts G m := by
    refine ⟨fun i j => by simp [m,F.adj_comm i j],fun i j h => ?_,fun i => ?_⟩
    · exact ite_eq_right (fun he => h (hf he))
    · rw [degree];split <;> decide
  have hm : Hits m (P ∪ Aᶜ) := by
    intro S hS hn
    by_cases hs : S ⊆ A
    · have hc : ClosedUnits F S := by
        intro i hi
        refine ⟨by rw [hd,ite_eq_left (hs hi)],?_⟩
        intro j hj
        exact (hS i j (by simp [m,mem_neigh.mp hj])).mp hi
      obtain ⟨i,hi,hp⟩ := not_disjoint_iff.mp (hp S hn hc)
      exact ⟨i,hi,mem_union_left _ hp⟩
    obtain ⟨i,hi,ho⟩ := not_subset.mp hs
    exact ⟨i,hi,mem_union_right _ (mem_compl.mpr ho)⟩
  have hl : length m = A.card := by
    unfold length
    simp_rw [degree]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
    push_cast
    ring
  obtain ⟨t,ht,hcost⟩ := patch hg h hm
  have hub : ((P ∪ Aᶜ).card : ℝ) ≤ P.card + (Aᶜ.card : ℝ) := by exact_mod_cast card_union_le P Aᶜ
  exact ⟨t,ht,by linarith⟩

theorem factor (hg : G.Connected) (hf : F ≤ G)
    (hd : ∀ v, (neigh F v).card = 2) (hp : CycleHit F P) :
    ∃ t, Tour G t ∧ length t ≤ Fintype.card V + 2 * ((P.card : ℝ) - 1) := by
  simpa using packed hg hf (A:=univ) (by simp [hd]) hp

/-- The finite floor applies, for example, to any graph with a 2-factor
whose cycles all have length at least six. Only an average is needed. -/
theorem factor_floor (hn : 4 ≤ Fintype.card V) (hg : G.Connected) (hf : F ≤ G)
    (hd : ∀ v, (neigh F v).card = 2) (hp : CycleHit F P)
    (hcount : 6 * P.card ≤ Fintype.card V + 2) :
    tsp G ≤ (⌊4 * (LP G - 1) / 3⌋ : ℤ) := by
  obtain ⟨t,ht,hc⟩ := factor hg hf hd hp
  have he := card_le_LP (by omega : 2 ≤ Fintype.card V)
    ((feasible_iff_connected (by omega)).mpr hg)
  have hb : (6:ℝ) * P.card ≤ (Fintype.card V : ℝ) + 2 := by exact_mod_cast hcount
  exact ht.tsp_le.trans (ht.le_floor (by linarith))

def Efficient (G : SimpleGraph V) (x : V → V → ℝ) :=
  ∃ (A P : Finset V) (F : SimpleGraph V), F ≤ G ∧
    (∀ v, (neigh F v).card = if v ∈ A then 2 else 0) ∧ CycleHit F P ∧
      3 * (A.card + 2 * (P.card + (Aᶜ.card : ℝ) - 1)) ≤ 4 * cost x

theorem easy {x : V → V → ℝ} (hg : G.Connected) (h : Efficient G x) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x := by
  obtain ⟨A,P,F,hf,hd,hp,hcost⟩ := h
  obtain ⟨t,ht,hc⟩ := packed hg hf hd hp
  exact ⟨t,ht,by linarith⟩
end Gap.Patch
